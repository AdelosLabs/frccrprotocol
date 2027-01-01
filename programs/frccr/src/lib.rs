//! FR-CCR on Solana (prototype). Specification: FR-CCR.md section 2.
//!
//! An account is a PDA named by a label derived from its owner's key. It is controlled only by hash credentials:
//!   commit(c)  during an attempt's window (opens with the first included commitment, lasts dcom slots);
//!   reveal(s)  after the window closes, opening one eligible digest; the action executes and the cell advances.
//! An attempt with no accepted reveal dies dcom + drev slots after it opened, and the next attempt (an independent
//! credential under the same root) becomes current. After 2^height dead attempts the account switches to its
//! recovery track (an independent key), which may only rotate roots. The recovery key can also start a claim while the
//! main track is live (the everyday key was lost, not used up): after RECOVERY_DELAY_SLOTS the account moves to its
//! recovery track, and any executed main-track action before then cancels the claim. Deposits escalate with the attempt index and
//! stay in the account. No signature from the owner is ever checked: the fee payer is just a relayer.

use anchor_lang::prelude::*;
use anchor_lang::solana_program::{instruction::{AccountMeta, Instruction}, program::invoke_signed};
use frccr_core as fr;
use frccr_core::guard;

declare_id!("678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe");

// Who made this program, readable by anyone who looks at it on chain: the security.txt block explorers show, and the
// maker's mark. Only in the on-chain binary, so a crate that links this one as a library carries neither twice.
#[cfg(all(target_os = "solana", not(feature = "no-entrypoint")))]
#[no_mangle]
#[used]
pub static SECURITY_TXT: &str = fr::SECURITY_TXT;
#[cfg(all(target_os = "solana", not(feature = "no-entrypoint")))]
#[no_mangle]
#[used]
pub static FRCCR_MAKER: [u8; 20] = fr::MAKER;

pub const MAX_M: usize = 8;
pub const RECENT: usize = 32;
pub const NONE: u64 = u64::MAX;
pub const MODE_MAIN: u8 = 0;
pub const MODE_RECOVERY: u8 = 1;
pub const MODE_FROZEN: u8 = 2;
pub const SEED: &[u8] = b"frccr";
/// The native vote program. Since Alpenglow, a vote account's `root_slot` is written only by the runtime when it
/// processes a verified finalization certificate (Agave 4.4.2+, Firedancer), and the bank hash covers the write.
pub const VOTE_PROGRAM: Pubkey = anchor_lang::pubkey!("Vote111111111111111111111111111111111111111");
/// If no vote account proves the close is final, a reveal is still accepted this many slots after the close
/// (capped at half the reveal phase), so a leader omitting certificates can only delay, never freeze.
pub const FALLBACK_SLOTS: u64 = 32;
pub const SCHEME_ED25519: u8 = 0;
pub const SCHEME_FALCON512: u8 = 1;
pub const SCHEME_WOTS: u8 = 2;
/// The guard region's length (`frccr_core::guard::LEN`), written out for the IDL.
pub const GUARD_LEN: usize = 765;
const _: () = assert!(GUARD_LEN == guard::LEN);
/// Where the guard starts in the account: the same offset `programs/frccr-fast` uses (`O_GUARD`), the wallet's
/// `alarms::GUARD_AT` and the client's `GUARD_AT`, so a vault migrated by either build reads the same.
pub const GUARD_AT: usize = 1200;
const _: () = assert!(Vault::SPACE == GUARD_AT + GUARD_LEN); // 1965, as programs/frccr-fast SPACE
/// How long a recovery claim waits before it can finish: about 7 days of 400 ms slots. Long enough for the holder of the
/// everyday key to notice and cancel (any main-track action does), short enough that a lost key is not a lost account.
pub const RECOVERY_DELAY_SLOTS: u64 = 1_512_000;
/// The same wait on a local test validator, so tests run in seconds. Chosen by the account's own committed cluster
/// tag, which a devnet or mainnet account can never carry.
pub const LOCALNET_RECOVERY_DELAY_SLOTS: u64 = 30;

#[program]
pub mod frccr {
    use super::*;

    /// Create an account. Anyone may pay; the label is unpredictable before this call (it comes from the owner's key).
    pub fn register(ctx: Context<Register>, label: [u8; 32], params: ParamsData, main_root: [u8; 48], rec_root: [u8; 48]) -> Result<()> {
        require!(params.core().validate(), E::BadParams);
        // a mainnet build takes mainnet accounts only: a test tag there would carry the 30-slot recovery wait
        #[cfg(feature = "mainnet")]
        require!(params.core().cluster == MAINNET_CLUSTER, E::BadParams);
        let v = &mut ctx.accounts.vault;
        v.label = label;
        v.bump = ctx.bumps.vault;
        v.params = params;
        v.epoch = 0;
        v.mode = MODE_MAIN;
        v.main = Track { i: 0, j: 0, root: main_root };
        v.rec = Track { i: 0, j: 0, root: rec_root };
        v.open_at = NONE;
        v.c_len = 0;
        v.c = [[0; 48]; MAX_M];
        v.recent = [[0; 16]; RECENT];
        v.recent_pos = 0;
        v.session = Session::default();
        v.claim_at = 0;
        v.guard = [0; GUARD_LEN];
        Ok(())
    }

    /// Post a commitment digest for the current attempt. Anyone may post; the payer pays deposit(j) into the account,
    /// and M times that for the commitment that opens the window, so an attempt costs whoever burns it M deposits even
    /// when the burner keeps every other commitment out.
    pub fn commit(ctx: Context<Commit>, track: u8, i: u64, j: u32, digest: [u8; 48]) -> Result<()> {
        let slot = Clock::get()?.slot;
        let deposit;
        {
            let v = &mut ctx.accounts.vault;
            v.advance(slot);
            v.require_current(track, i, j)?;
            match v.phase(slot) {
                Phase::Idle => { v.open_at = slot; guard::set_open_track(&mut v.guard, track); }
                Phase::Open => require!(v.open_track() == track, E::WrongTrack),
                _ => return err!(E::WindowClosed),
            }
            let m = v.params.m as usize;
            require!(!v.c[..v.c_len as usize].contains(&digest), E::Duplicate);
            require!((v.c_len as usize) < m, E::WindowFull);
            let n = v.c_len as usize;
            v.c[n] = digest;
            v.c_len += 1;
            let d = v.deposit(j);
            deposit = if n == 0 { d.saturating_mul(m as u64) } else { d };
        }
        anchor_lang::system_program::transfer(
            CpiContext::new(
                ctx.accounts.system_program.key(),
                anchor_lang::system_program::Transfer { from: ctx.accounts.payer.to_account_info(), to: ctx.accounts.vault.to_account_info() },
            ),
            deposit,
        )?;
        Ok(())
    }

    /// Open an eligible digest with the attempt's credential and execute the committed action, or, when the account's
    /// policy says it is outside the policy, hold it (docs/GUARD.md): the cell is consumed either way.
    /// `n_vote`: the first `n_vote` remaining accounts are vote accounts used as a finality witness (the finality
    /// guard); the rest belong to the action. A held action uses none of them.
    pub fn reveal<'info>(ctx: Context<'info, Reveal<'info>>, track: u8, i: u64, j: u32, secret: [u8; 48], head: [u8; 48],
                         path: Vec<[u8; 48]>, action: Vec<u8>, n_vote: u8) -> Result<()> {
        let slot = Clock::get()?.slot;
        let vault_key = ctx.accounts.vault.key();
        let nv = n_vote as usize;
        require!(ctx.remaining_accounts.len() >= nv, E::AccountsMismatch);
        let (votes, rem) = ctx.remaining_accounts.split_at(nv);
        let (label, bump, kind, cleared) = {
            let v = &mut ctx.accounts.vault;
            v.advance(slot);
            v.require_current(track, i, j)?;
            require!(v.phase(slot) == Phase::Reveal, E::NotRevealPhase);
            require!(v.open_track() == track, E::WrongTrack);
            // finality guard: the close of this attempt must be provably final, or long past
            // (docs/QUANTUM-STRICT.md): vote accounts, Afterglow's checkpoint and the epoch-stakes table may witness
            let close = v.open_at + v.params.dcom as u64;
            let strict = v.params.core().strict();
            let fallback = if strict { v.params.drev as u64 / 2 } else { FALLBACK_SLOTS.min(v.params.drev as u64 / 2) };
            if slot < close.saturating_add(fallback) {
                let datas = votes.iter().map(|a| a.try_borrow_data()).collect::<core::result::Result<Vec<_>, _>>()?;
                let keys: Vec<[u8; 32]> = votes.iter().map(|a| a.key.to_bytes()).collect();
                let mut ws = Vec::with_capacity(votes.len());
                for ((a, d), k) in votes.iter().zip(&datas).zip(&keys) {
                    let owner = a.owner.to_bytes();
                    ws.push(if owner == VOTE_PROGRAM.to_bytes() { fr::finality::Witness::Vote { key: k, root: vote_root(d) } }
                        else if *k == fr::afterglow::LATEST && owner == fr::afterglow::PROGRAM {
                            fr::finality::Witness::Checkpoint(fr::afterglow::latest_slot_here(k, &owner, d)) }
                        else if *k == fr::finality::STAKES_CURRENT && owner == fr::finality::STAKES_PROGRAM { fr::finality::Witness::Stakes(d) }
                        else { return err!(E::NotAVoteAccount) });
                }
                require!(fr::finality::proven(close, Clock::get()?.epoch, strict, &ws), E::FinalityNotProven);
            }
            let p = v.params.core();
            require!(p.path_len(j) == Some(path.len()), E::BadPath);
            let cx = v.ctx(&crate::ID, track, i, j);
            let root = v.get_track(track).ok_or(error!(E::WrongTrack))?.root;
            // 1. the credential: H0(ctx, s) = head, and head sits at index j under this cell's root
            require!(fr::head(&cx, &secret) == head, E::BadCredential);
            require!(fr::proved_root(&p, &cx, &head, &path) == Some(root), E::BadCredential);
            // 2. an eligible digest opens to exactly this action
            let c = fr::commitment(&cx, &action, &secret);
            require!(v.c[..v.c_len as usize].contains(&c), E::NotCommitted);
            // 3. the action is canonical for this account, cell and track
            let a = fr::Action::decode(&action).map_err(|_| error!(E::BadAction))?;
            require!(a.cluster == p.cluster && a.program == crate::ID.to_bytes() && a.label == v.label
                && a.epoch == v.epoch && a.track == track && a.i == i, E::BadAction);
            require!(!v.recent.contains(&a.request_id) || a.request_id == [0; 16], E::DuplicateRequest);
            if track == fr::TRACK_RECOVERY { require!(matches!(strip(&a.kind), fr::Kind::Rotate { .. }), E::RecoveryOnlyRotates); }
            // 4. the guard: inside the policy it executes now, outside it is held
            // a bound call whose accounts the guard can follow runs inside the policy, checked after it ran (GUARD.md 8)
            let cleared = clearance(&v.guard, &vault_key, &a.kind, rem);
            let verdict = guard::classify_with(guard::View(&v.guard), &a.kind, track == fr::TRACK_RECOVERY, slot, &vault_key.to_bytes(),
                                               cleared.as_ref().map(|c| c.native));
            let cleared = if matches!(verdict, guard::Verdict::Execute { .. }) && guard::View(&v.guard).active() { cleared } else { None };
            if verdict == guard::Verdict::Hold { let e = v.epoch; guard::hold(&mut v.guard, &action, slot, e).map_err(gerr)?; }
            let digest = fr::h(b"frccr.v2.receipt\0", &[&action]);
            emit!(Authorized { label: v.label, epoch: v.epoch, track, i, j, action_digest: digest });
            // effects first: consume the cell before any outside call
            // any action the everyday key reveals cancels a pending recovery claim, unless the account is locked (the
            // recovery or duress veto outranks the everyday key) and any pending heir claim (the owner is alive)
            if track != fr::TRACK_RECOVERY {
                if v.claim_at != 0 && !guard::View(&v.guard).locked() {
                    v.claim_at = 0;
                    emit!(RecoveryCancelled { label: v.label, slot });
                }
                if guard::owner_acted(&mut v.guard) { emit!(HeirCancelled { label: v.label, slot }); }
            }
            v.set_track(track, Track { i: i + 1, j: 0, root: a.next_root });
            v.open_at = NONE;
            v.c_len = 0;
            if a.request_id != [0; 16] {
                let pos = v.recent_pos as usize;
                v.recent[pos] = a.request_id;
                v.recent_pos = ((pos + 1) % RECENT) as u8;
            }
            if let guard::Verdict::Execute { out } = verdict {
                if guard::View(&v.guard).active() { guard::charge(&mut v.guard, slot, out); }
                v.effects(&a.kind, track, i)?;
            } else {
                let (d, mature, _) = guard::View(&v.guard).held().ok_or(error!(E::NotHeld))?;
                emit!(Held { label: v.label, digest: d, mature });
                msg!("frccr: held cell {} attempt {} track {} until slot {}", i, j, track, mature);
                return Ok(());
            }
            (v.label, v.bump, a.kind, cleared)
        };
        msg!("frccr: executed cell {} attempt {} track {}", i, j, track);
        execute(&ctx.accounts.vault.to_account_info(), &vault_key, &label, bump, kind, rem, cleared.as_ref())
    }

    /// Execute the held action once its hold is over and nobody vetoed it. Permissionless: `action` must be the bytes
    /// that were held, and the remaining accounts are the action's, as for a reveal.
    pub fn execute_held<'info>(ctx: Context<'info, Reveal<'info>>, action: Vec<u8>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let vault_key = ctx.accounts.vault.key();
        let (label, bump, kind) = {
            let v = &mut ctx.accounts.vault;
            v.advance(slot);
            require!(v.mode == MODE_MAIN, E::WrongTrack);
            let e = v.epoch;
            guard::release(&mut v.guard, &action, slot, e).map_err(gerr)?;
            let a = fr::Action::decode(&action).map_err(|_| error!(E::BadAction))?;
            let p = v.params.core();
            require!(a.cluster == p.cluster && a.program == crate::ID.to_bytes() && a.label == v.label && a.epoch == v.epoch, E::BadAction);
            let out = guard::outflow(guard::View(&v.guard), &a.kind, &vault_key.to_bytes());
            if guard::View(&v.guard).active() { guard::charge(&mut v.guard, slot, out); }
            v.effects(&a.kind, a.track, a.i)?;
            emit!(HeldExecuted { label: v.label, digest: guard::held_digest(&action) });
            (v.label, v.bump, a.kind)
        };
        execute(&ctx.accounts.vault.to_account_info(), &vault_key, &label, bump, kind, ctx.remaining_accounts, None)
    }

    /// Fast path: the current session key moves lamports in one transaction, within its cap and before it expires.
    pub fn session_transfer(ctx: Context<SessionTransfer>, lamports: u64) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        require!(v.mode != MODE_FROZEN, E::Frozen);
        require!(!guard::View(&v.guard).locked(), E::Locked);
        require!(v.session.scheme == SCHEME_ED25519, E::NoSession);
        require!(v.session.key != [0; 32] && v.session.key == ctx.accounts.session.key().to_bytes(), E::NoSession);
        require!(slot <= v.session.expires_slot, E::SessionExpired);
        let spent = v.session.spent.checked_add(lamports).ok_or(error!(E::SessionCap))?;
        require!(spent <= v.session.cap, E::SessionCap);
        v.session.spent = spent;
        let src = ctx.accounts.vault.to_account_info();
        pay(&src, &ctx.accounts.to.to_account_info(), lamports)
    }

    /// Fast path with a Falcon-512 session key: no transaction signature from the key, which cannot sign Solana
    /// transactions; instead `sig` signs the canonical message for (vault, epoch, seq, to, lamports). Any relayer may submit.
    /// `prepared` is the key in prepared form (crates/frccr-fnvrfy `prepare`), checked against the granted hash.
    pub fn session_transfer_falcon(ctx: Context<SessionTransferFalcon>, lamports: u64, seq: u64, prepared: Vec<u8>, sig: Vec<u8>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        require!(v.mode != MODE_FROZEN, E::Frozen);
        require!(!guard::View(&v.guard).locked(), E::Locked);
        require!(v.session.scheme == SCHEME_FALCON512 && v.session.key != [0; 32], E::NoSession);
        require!(prepared.len() == fr::FALCON512_PREPARED_LEN && fr::falcon_key_hash(&prepared) == v.session.key, E::NoSession);
        require!(slot <= v.session.expires_slot, E::SessionExpired);
        require!(seq == v.session.seq, E::SessionReplay);
        let spent = v.session.spent.checked_add(lamports).ok_or(error!(E::SessionCap))?;
        require!(spent <= v.session.cap, E::SessionCap);
        let m = fr::falcon_session_msg(&crate::ID.to_bytes(), &v.label, v.epoch, seq, &ctx.accounts.to.key().to_bytes(), lamports);
        require!(falcon_verify(&prepared, &sig, &m), E::BadSessionSignature);
        v.session.spent = spent;
        v.session.seq = seq + 1;
        let src = ctx.accounts.vault.to_account_info();
        pay(&src, &ctx.accounts.to.to_account_info(), lamports)
    }

    /// Fast path with a Winternitz session (hash-only): `sig` is a one-time signature by leaf `seq - base` of the
    /// granted tree over (program, label, epoch, seq, to, lamports), and `path` proves the leaf under the granted root.
    /// The counter moves on with every payment, so a leaf signs at most one executed payment. Any relayer may submit.
    pub fn session_transfer_wots(ctx: Context<SessionTransferFalcon>, lamports: u64, seq: u64, sig: Vec<u8>, path: Vec<u8>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        require!(v.mode != MODE_FROZEN, E::Frozen);
        require!(!guard::View(&v.guard).locked(), E::Locked);
        require!(v.session.scheme == SCHEME_WOTS && v.session.key != [0; 32], E::NoSession);
        require!(slot <= v.session.expires_slot, E::SessionExpired);
        require!(seq == v.session.seq, E::SessionReplay);
        let leaf = seq.checked_sub(guard::View(&v.guard).wots_base()).filter(|l| *l < 1 << guard::WOTS_HEIGHT).ok_or(error!(E::SessionCap))?;
        let spent = v.session.spent.checked_add(lamports).ok_or(error!(E::SessionCap))?;
        require!(spent <= v.session.cap, E::SessionCap);
        let m = guard::wots_msg(&crate::ID.to_bytes(), &v.label, v.epoch, seq, &ctx.accounts.to.key().to_bytes(), lamports);
        require!(guard::wots_verify(&v.session.key, &v.label, v.epoch, leaf as u32, &m, &sig, &path), E::BadSessionSignature);
        v.session.spent = spent;
        v.session.seq = seq + 1;
        let src = ctx.accounts.vault.to_account_info();
        pay(&src, &ctx.accounts.to.to_account_info(), lamports)
    }

    /// Grow a vault created before the session scheme and counter existed. Permissionless; the payer funds the rent.
    pub fn migrate(ctx: Context<Migrate>) -> Result<()> {
        let ai = ctx.accounts.vault.to_account_info();
        require!(ai.owner == &crate::ID, E::AccountsMismatch);
        {
            let d = ai.try_borrow_data()?;
            require!(d.len() >= 8 && d[..8] == *Vault::DISCRIMINATOR, E::AccountsMismatch);
            if d.len() >= Vault::SPACE { return Ok(()); }
        }
        let need = Rent::get()?.minimum_balance(Vault::SPACE).saturating_sub(ai.lamports());
        if need > 0 {
            anchor_lang::system_program::transfer(
                CpiContext::new(ctx.accounts.system_program.key(),
                    anchor_lang::system_program::Transfer { from: ctx.accounts.payer.to_account_info(), to: ai.clone() }),
                need)?;
        }
        ai.resize(Vault::SPACE)?;
        Ok(())
    }

    /// Apply any due death (attempt timeout) without doing anything else. Permissionless; wallets never need it.
    pub fn poke(ctx: Context<Poke>) -> Result<()> {
        let slot = Clock::get()?.slot;
        ctx.accounts.vault.advance(slot);
        Ok(())
    }

    /// Start a recovery claim while the main track is live: the recovery key reveals the credential of its current
    /// attempt (i, j) directly, with no commitment, because the only thing it can do is start this timer, so a copy of
    /// the secret taken from the mempool can only submit the same claim. The attempt is retired at once, so that
    /// credential is never current again. One claim at a time, and only with two attempts after this one
    /// (`machine::bare_spare`), so finishing the claim can skip one and still leave a fresh one for the rotation.
    pub fn recovery_claim(ctx: Context<Poke>, i: u64, j: u32, secret: [u8; 48], head: [u8; 48], path: Vec<[u8; 48]>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        v.advance(slot);
        require!(v.mode == MODE_MAIN, E::WrongTrack);
        require!(v.claim_at == 0, E::ClaimPending);
        require!(v.rec.i == i && v.rec.j == j, E::NotCurrent);
        let p = v.params.core();
        require!(fr::machine::bare_spare(j, p.attempts()), E::RecoveryExhausted); // room for the skip and a rotation
        require!(p.path_len(j) == Some(path.len()), E::BadPath);
        let cx = v.ctx(&crate::ID, fr::TRACK_RECOVERY, i, j);
        require!(fr::head(&cx, &secret) == head, E::BadCredential);
        require!(fr::proved_root(&p, &cx, &head, &path) == Some(v.rec.root), E::BadCredential);
        v.rec.j += 1;
        v.claim_at = slot.max(1);
        let due = v.claim_at.saturating_add(recovery_delay(&p));
        emit!(RecoveryClaimed { label: v.label, slot, due });
        msg!("frccr: recovery claimed, due at slot {}", due);
        Ok(())
    }

    /// Finish a recovery claim whose wait is over: the account moves to its recovery track, where only the recovery
    /// key acts and its only action is to set new keys. Permissionless. Any open main-track attempt is dropped (its
    /// deposits stay in the account) and the session ends, since the everyday key that granted it is presumed lost.
    /// Like every entry into recovery mode it skips the recovery attempt that was current (`machine::enter_recovery`):
    /// a bare recovery reveal sent while the claim was pending may have published it, even though it was refused.
    pub fn recovery_finish(ctx: Context<Poke>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        v.advance(slot);
        require!(v.mode == MODE_MAIN, E::WrongTrack);
        require!(v.claim_at != 0, E::NoClaim);
        let due = v.claim_at.saturating_add(recovery_delay(&v.params.core()));
        require!(slot >= due, E::ClaimNotDue);
        v.mode = MODE_RECOVERY;
        // a recovery-key veto refused while the claim was pending still published its secret: skip that attempt
        v.rec.j = fr::machine::enter_recovery(v.rec.j, v.params.core().attempts());
        v.claim_at = 0;
        v.open_at = NONE;
        v.c_len = 0;
        v.session = Session::ended(v.session.seq);
        emit!(RecoveryFinished { label: v.label, slot });
        Ok(())
    }

    /// Veto with the recovery key: a bare reveal of the recovery track's current credential, with one fixed effect
    /// (cancel the held action and any heir claim, and lock the account until the recovery track rotates). The attempt
    /// is retired when this lands. Its secret is public as soon as it is sent, landed or not, which is harmless in main
    /// mode because the recovery track cannot commit there; every way into recovery mode skips the attempt that was
    /// current (`machine::enter_recovery`), and a bare reveal needs two attempts after it (`machine::bare_spare`) so the
    /// skip always has room. Refused while a claim is pending (veto first, then claim).
    /// A main or device key never vetoes this way: a bare reveal of its credential could be withheld and reused under
    /// a commitment for a different action. It reveals `Kind::Veto`, an action like any other.
    pub fn veto(ctx: Context<Poke>, track: u8, i: u64, j: u32, secret: [u8; 48], head: [u8; 48], path: Vec<[u8; 48]>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        v.advance(slot);
        require!(v.mode == MODE_MAIN, E::WrongTrack);
        require!(track == fr::TRACK_RECOVERY, E::WrongTrack); // main and device keys veto with Kind::Veto
        require!(v.claim_at == 0, E::ClaimPending); // veto first, then claim
        let t = v.get_track(track).ok_or(error!(E::WrongTrack))?;
        require!(t.i == i && t.j == j, E::NotCurrent);
        let p = v.params.core();
        require!(fr::machine::bare_spare(j, p.attempts()), E::NoAttemptToSpare); // room for the skip and a rotation
        require!(p.path_len(j) == Some(path.len()), E::BadPath);
        let cx = v.ctx(&crate::ID, track, i, j);
        require!(fr::head(&cx, &secret) == head, E::BadCredential);
        require!(fr::proved_root(&p, &cx, &head, &path) == Some(t.root), E::BadCredential);
        v.set_track(track, Track { i, j: j + 1, root: t.root });
        if v.open_at != NONE && v.open_track() == track { v.open_at = NONE; v.c_len = 0; }
        guard::veto(&mut v.guard, guard::Vetoer::Recovery, None).map_err(gerr)?;
        emit!(Vetoed { label: v.label, who: track, slot });
        Ok(())
    }

    /// Veto with a hash chain: `who` 0 or 1 is a guardian, who pays the account its veto deposit; 2 is the duress
    /// code, which also locks the account. `x` is the chain's next value (H(x) is the stored tip).
    pub fn veto_chain(ctx: Context<Commit>, who: u8, x: [u8; 48]) -> Result<()> {
        let slot = Clock::get()?.slot;
        let deposit = {
            let v = &mut ctx.accounts.vault;
            v.advance(slot);
            require!(v.mode == MODE_MAIN, E::WrongTrack);
            let w = match who { 0 | 1 => guard::Vetoer::Guardian(who as usize), 2 => guard::Vetoer::Duress, _ => return err!(E::BadChain) };
            let d = guard::veto(&mut v.guard, w, Some(&x)).map_err(gerr)?;
            emit!(Vetoed { label: v.label, who: 16 + who, slot });
            d
        };
        if deposit > 0 {
            anchor_lang::system_program::transfer(
                CpiContext::new(ctx.accounts.system_program.key(),
                    anchor_lang::system_program::Transfer { from: ctx.accounts.payer.to_account_info(), to: ctx.accounts.vault.to_account_info() }),
                deposit)?;
        }
        Ok(())
    }

    /// The heir starts the inheritance wait with the next value of the heir chain. Any action the everyday key
    /// reveals, and any veto, cancels it.
    pub fn heir_claim(ctx: Context<Poke>, x: [u8; 48]) -> Result<()> {
        let slot = Clock::get()?.slot;
        let v = &mut ctx.accounts.vault;
        v.advance(slot);
        require!(v.mode == MODE_MAIN, E::WrongTrack);
        require!(!guard::View(&v.guard).locked(), E::Locked);
        let due = guard::heir_claim(&mut v.guard, &x, slot).map_err(gerr)?;
        emit!(HeirClaimed { label: v.label, slot, due });
        Ok(())
    }

    /// Finish an heir claim whose wait is over: the balance above rent goes to the named heir and the account freezes.
    /// Permissionless.
    pub fn heir_finish(ctx: Context<HeirFinish>) -> Result<()> {
        let slot = Clock::get()?.slot;
        let amount = {
            let v = &mut ctx.accounts.vault;
            v.advance(slot);
            require!(v.mode == MODE_MAIN, E::WrongTrack);
            require!(!guard::View(&v.guard).locked(), E::Locked);
            let to = guard::heir_due(&v.guard, slot).map_err(gerr)?;
            require!(ctx.accounts.heir.key().to_bytes() == to, E::AccountsMismatch);
            v.mode = MODE_FROZEN;
            v.open_at = NONE;
            v.c_len = 0;
            v.session = Session::ended(v.session.seq);
            let ai = v.to_account_info();
            ai.lamports().saturating_sub(Rent::get()?.minimum_balance(ai.data_len()))
        };
        let src = ctx.accounts.vault.to_account_info();
        pay(&src, &ctx.accounts.heir.to_account_info(), amount)?;
        emit!(HeirPaid { label: ctx.accounts.vault.label, to: ctx.accounts.heir.key(), lamports: amount });
        Ok(())
    }
}

/// The action under its wrappers: a Bound's inner action, then a Solo's.
fn strip(k: &fr::Kind) -> &fr::Kind {
    let k = if let fr::Kind::Bound { inner, .. } = k { inner } else { k };
    if let fr::Kind::Solo(inner) = k { inner } else { k }
}

fn gerr(e: guard::GuardError) -> Error {
    use guard::GuardError as G;
    match e {
        G::HoldBusy => error!(E::HoldBusy), G::NotHeld => error!(E::NotHeld), G::NotMature => error!(E::NotMature),
        G::Locked => error!(E::Locked), G::BadChain => error!(E::BadChain), G::NoDevice => error!(E::WrongTrack),
        G::NoHeir => error!(E::NoHeir), G::HeirNotDue => error!(E::HeirNotDue), G::ClaimPending => error!(E::ClaimPending),
    }
}

const TOKEN_PROGRAM: Pubkey = anchor_lang::pubkey!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022_PROGRAM: Pubkey = anchor_lang::pubkey!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");

/// The balance an expectation watches: lamports, or the amount of an SPL token account (Token or Token-2022 owned).
fn balance(what: u8, a: &AccountInfo) -> Result<i128> {
    if what == fr::EXPECT_LAMPORTS { return Ok(a.lamports() as i128); }
    require!(*a.owner == TOKEN_PROGRAM || *a.owner == TOKEN_2022_PROGRAM, E::AccountsMismatch);
    let d = a.try_borrow_data()?;
    require!(d.len() >= 72, E::AccountsMismatch);
    Ok(u64::from_le_bytes(d[64..72].try_into().unwrap()) as i128)
}

/// The accounts a bound action's calls are passed, as the guard reads them (the vault left out: its data is FR-CCR's).
/// None when some account is missing, which `execute` refuses anyway.
fn seen_of<'a>(vault_key: &Pubkey, kind: &fr::Kind, rem: &'a [AccountInfo]) -> Option<(Vec<([u8; 32], [u8; 32], bool, bool, u64)>, Vec<core::cell::Ref<'a, &'a mut [u8]>>)> {
    let mut head = Vec::new();
    let mut data = Vec::new();
    for (key, writable) in guard::call_accounts(kind) {
        if key == vault_key.to_bytes() { continue; }
        let a = rem.iter().find(|a| a.key.to_bytes() == key)?;
        head.push((key, a.owner.to_bytes(), writable, a.executable, a.lamports()));
        data.push(a.try_borrow_data().ok()?);
    }
    Some((head, data))
}

fn seen<'a>(head: &[([u8; 32], [u8; 32], bool, bool, u64)], data: &'a [core::cell::Ref<'a, &'a mut [u8]>]) -> Vec<guard::Seen<'a>> {
    head.iter().zip(data).map(|(&(key, owner, writable, exec, lamports), d)| guard::Seen { key, owner, writable, exec, lamports, data: &d[..] }).collect()
}

/// Clear a bound call's accounts for the precise rule (`guard::snapshot`), or None (the call is held).
fn clearance(g: &[u8], vault_key: &Pubkey, kind: &fr::Kind, rem: &[AccountInfo]) -> Option<guard::Cleared> {
    let fr::Kind::Bound { expect, .. } = kind else { return None };
    let (head, data) = seen_of(vault_key, kind, rem)?;
    guard::snapshot(guard::View(g), &vault_key.to_bytes(), &crate::ID.to_bytes(), expect, &seen(&head, &data), &guard::call_programs(kind))
}

/// Run an authorized action. Remaining accounts, in order: the action's own, then one per expectation of a Bound,
/// then the instructions sysvar for a Solo. `cleared`: what the precise rule checks once the calls ran.
fn execute<'info>(vault_info: &AccountInfo<'info>, vault_key: &Pubkey, label: &[u8; 32], bump: u8, kind: fr::Kind,
                  rem: &[AccountInfo<'info>], cleared: Option<&guard::Cleared>) -> Result<()> {
    let whole = kind.clone();
    let (expect, kind) = match kind { fr::Kind::Bound { expect, inner } => (expect, *inner), k => (Vec::new(), k) };
    let (solo, kind) = match kind { fr::Kind::Solo(inner) => (true, *inner), k => (false, k) };
    let rem = if solo {
        let (sys, r) = rem.split_last().ok_or(error!(E::NotAlone))?;
        require!(sys.key.to_bytes() == fr::INSTRUCTIONS_SYSVAR && fr::solo_ok(&sys.try_borrow_data()?, &crate::ID.to_bytes()), E::NotAlone);
        r
    } else { rem };
    require!(rem.len() >= expect.len(), E::AccountsMismatch);
    let (rem, watch) = rem.split_at(rem.len() - expect.len());
    let mut before = Vec::with_capacity(expect.len());
    for (e, a) in expect.iter().zip(watch) {
        require!(a.key.to_bytes() == e.account, E::AccountsMismatch);
        before.push(balance(e.what, a)?);
    }
    let items: Vec<fr::Kind> = match kind { fr::Kind::Batch(v) => v, k => vec![k] };
    let mut off = 0usize;
    for k in items {
        match k {
            fr::Kind::Transfer { to, lamports } => {
                let dst = rem.get(off).ok_or(error!(E::AccountsMismatch))?;
                require!(dst.key.to_bytes() == to, E::AccountsMismatch);
                pay(vault_info, dst, lamports)?;
                off += 1;
            }
            fr::Kind::Tip { lamports } => {
                // the recipient is whoever the submitter put here; only the amount is committed
                let dst = rem.get(off).ok_or(error!(E::AccountsMismatch))?;
                pay(vault_info, dst, lamports)?;
                off += 1;
            }
            fr::Kind::Invoke { program, metas, data } => {
                require!(program != crate::ID.to_bytes(), E::NoReentry);
                let n = metas.len() + 1;
                require!(rem.len() >= off + n, E::AccountsMismatch);
                let sl = &rem[off..off + n];
                require!(sl[0].key.to_bytes() == program && sl[0].executable, E::AccountsMismatch);
                let mut ams = Vec::with_capacity(metas.len());
                for (q, m) in metas.iter().enumerate() {
                    require!(sl[q + 1].key.to_bytes() == m.pubkey, E::AccountsMismatch);
                    // the account's PDA is the only signer FR-CCR provides
                    require!(!m.is_signer || m.pubkey == vault_key.to_bytes(), E::AccountsMismatch);
                    let pk = Pubkey::new_from_array(m.pubkey);
                    ams.push(if m.is_writable { AccountMeta::new(pk, m.is_signer) } else { AccountMeta::new_readonly(pk, m.is_signer) });
                }
                let ix = Instruction { program_id: Pubkey::new_from_array(program), accounts: ams, data };
                let mut infos: Vec<AccountInfo<'info>> = sl[1..].to_vec();
                infos.push(sl[0].clone());
                infos.push(vault_info.clone());
                invoke_signed(&ix, &infos, &[&[SEED, label, &[bump]]])?;
                off += n;
            }
            // state changes only, applied before the run (`Vault::effects`)
            fr::Kind::Rotate { .. } | fr::Kind::Noop | fr::Kind::SessionGrant { .. } | fr::Kind::SessionGrantFalcon { .. }
            | fr::Kind::SessionGrantWots { .. } | fr::Kind::SessionRevoke | fr::Kind::SetPolicy { .. } | fr::Kind::SetGuardians { .. }
            | fr::Kind::SetDuress { .. } | fr::Kind::SetHeir { .. } | fr::Kind::AddDevice { .. } | fr::Kind::RevokeDevice { .. }
            | fr::Kind::Veto => {}
            // the decoder never puts these inside a batch or under a wrapper twice
            fr::Kind::Batch(_) | fr::Kind::Solo(_) | fr::Kind::Bound { .. } => return err!(E::BadAction),
        }
    }
    require!(off == rem.len(), E::AccountsMismatch);
    for ((e, a), b) in expect.iter().zip(watch).zip(before) {
        let d = balance(e.what, a)? - b;
        require!(d >= e.min as i128 && d <= e.max as i128, E::OutcomeOutOfBounds);
    }
    if let Some(c) = cleared {
        let (head, data) = seen_of(vault_key, &whole, rem).ok_or(error!(E::CallBrokeRule))?;
        require!(guard::after(c, &vault_key.to_bytes(), &seen(&head, &data)), E::CallBrokeRule);
    }
    Ok(())
}

/// The claim wait for an account with these parameters.
pub fn recovery_delay(p: &fr::Params) -> u64 {
    if cfg!(not(feature = "mainnet")) && p.cluster == LOCALNET_CLUSTER { LOCALNET_RECOVERY_DELAY_SLOTS } else { RECOVERY_DELAY_SLOTS }
}

/// SHA-256("solana-mainnet"): the only cluster tag a mainnet build registers (checked by the test below).
pub const MAINNET_CLUSTER: [u8; 32] = [56, 139, 86, 36, 199, 194, 146, 10, 0, 11, 33, 112, 93, 86, 128, 210, 75, 219, 185, 95, 110, 234, 44, 232, 57, 252, 163, 202, 113, 33, 94, 62];

/// SHA-256("solana-localnet"), the cluster tag local test accounts carry (checked by the test below).
pub const LOCALNET_CLUSTER: [u8; 32] = [191, 230, 23, 133, 55, 8, 104, 129, 237, 43, 76, 110, 87, 121, 197, 193, 226, 77, 88, 24, 37, 164, 88, 251, 63, 106, 83, 48, 240, 108, 28, 248];

/// Move lamports out of the program-owned account, keeping it rent-exempt.
fn pay<'a>(src: &AccountInfo<'a>, dst: &AccountInfo<'a>, lamports: u64) -> Result<()> {
    require!(dst.is_writable, E::AccountsMismatch);
    let keep = Rent::get()?.minimum_balance(src.data_len());
    require!(src.lamports().saturating_sub(lamports) >= keep, E::Insufficient);
    **src.try_borrow_mut_lamports()? -= lamports;
    **dst.try_borrow_mut_lamports()? += lamports;
    Ok(())
}

/// The current session key, if any. `scheme` says how `key` is checked (ed25519 signer, or the hash of a Falcon-512
/// key). `seq` counts Falcon session transfers over the vault's whole life and is never reset, so no signature replays.
#[derive(AnchorSerialize, AnchorDeserialize, Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Session { pub key: [u8; 32], pub expires_slot: u64, pub cap: u64, pub spent: u64, pub scheme: u8, pub seq: u64 }
impl Session {
    pub fn ended(seq: u64) -> Self { Session { seq, ..Session::default() } }
}

/// Verify a Falcon-512 (FN-DSA, raw message, no context) signature. The key is boxed to keep it off the 4 KB stack frame.
/// FN-DSA-512 verification against a prepared key (crates/frccr-fnvrfy): for an honestly prepared key, the answer
/// of fn-dsa-vrfy 0.4.0 for the original public key.
fn falcon_verify(prepared: &[u8], sig: &[u8], msg: &[u8]) -> bool {
    frccr_fnvrfy::Prepared::from_bytes(prepared).is_some_and(|k| frccr_fnvrfy::verify(&k, sig, msg))
}

/// Receipt for indexers and cross-chain relays: which account authorized which action, at which cell and attempt.
#[event]
pub struct Authorized { pub label: [u8; 32], pub epoch: u32, pub track: u8, pub i: u64, pub j: u32, pub action_digest: [u8; 48] }

/// A recovery claim started; it can finish at slot `due` unless the everyday key acts first. Wallets watch for this.
#[event]
pub struct RecoveryClaimed { pub label: [u8; 32], pub slot: u64, pub due: u64 }
#[event]
pub struct RecoveryCancelled { pub label: [u8; 32], pub slot: u64 }
#[event]
pub struct RecoveryFinished { pub label: [u8; 32], pub slot: u64 }
/// An action outside the policy was revealed and is held until `mature`; any veto before then cancels it.
#[event]
pub struct Held { pub label: [u8; 32], pub digest: [u8; 48], pub mature: u64 }
#[event]
pub struct HeldExecuted { pub label: [u8; 32], pub digest: [u8; 48] }
/// `who`: the track of a key veto (0 main, 1 recovery, 2 to 5 a device), 16 or 17 a guardian, 18 the duress code.
#[event]
pub struct Vetoed { pub label: [u8; 32], pub who: u8, pub slot: u64 }
#[event]
pub struct HeirClaimed { pub label: [u8; 32], pub slot: u64, pub due: u64 }
#[event]
pub struct HeirCancelled { pub label: [u8; 32], pub slot: u64 }
#[event]
pub struct HeirPaid { pub label: [u8; 32], pub to: Pubkey, pub lamports: u64 }

/// `root_slot` of a vote account (bincode `VoteStateVersions`: V1_14_11, V3 or V4), or None if absent/unparseable.
pub fn vote_root(d: &[u8]) -> Option<u64> {
    let u32_at = |p: usize| d.get(p..p + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()));
    let u64_at = |p: usize| d.get(p..p + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap()));
    let (mut p, vote_len) = match u32_at(0)? {
        1 => (4 + 32 + 32 + 1, 12usize),                      // V1_14_11: Lockout = slot u64 + count u32
        2 => (4 + 32 + 32 + 1, 13usize),                      // V3: LandedVote = latency u8 + Lockout
        3 => {                                                // V4
            let mut p = 4 + 32 * 4 + 2 + 2 + 8;
            p += if *d.get(p)? == 1 { 1 + 48 } else { 1 };     // Option<[u8; 48]> BLS key
            (p, 13usize)
        }
        _ => return None,
    };
    let n = u64_at(p)? as usize;
    if n > 64 { return None; }
    p += 8 + n * vote_len;
    match *d.get(p)? { 1 => u64_at(p + 1), _ => None }
}

#[derive(AnchorSerialize, AnchorDeserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamsData { pub cluster: [u8; 32], pub a_log2: u8, pub m: u8, pub dcom: u32, pub drev: u32, pub d0: u64, pub g: u32, pub cap: u8 }
impl ParamsData {
    pub fn core(&self) -> fr::Params {
        fr::Params { cluster: self.cluster, a_log2: self.a_log2, m: self.m, dcom: self.dcom, drev: self.drev, d0: self.d0, g: self.g, cap: self.cap }
    }
}

#[derive(AnchorSerialize, AnchorDeserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Track { pub i: u64, pub j: u32, pub root: [u8; 48] }

#[account]
pub struct Vault {
    pub label: [u8; 32],
    pub bump: u8,
    pub params: ParamsData,
    pub epoch: u32,
    pub mode: u8,
    pub main: Track,
    pub rec: Track,
    pub open_at: u64,
    pub c_len: u8,
    pub c: [[u8; 48]; MAX_M],
    pub recent: [[u8; 16]; RECENT],
    pub recent_pos: u8,
    pub session: Session,
    /// The slot a pending recovery claim started, or 0 for none (a vault grown by `migrate` reads 0, so it has none).
    pub claim_at: u64,
    /// The guard (docs/GUARD.md), read and written only through `frccr_core::guard`. All zero: no policy, nothing set.
    pub guard: [u8; GUARD_LEN],
}

impl Vault {
    pub const SPACE: usize = 8 + 32 + 1 + (32 + 1 + 1 + 4 + 4 + 8 + 4 + 1) + 4 + 1 + 2 * (8 + 4 + 48) + 8 + 1 + 48 * MAX_M + 16 * RECENT + 1 + (32 + 8 + 8 + 8 + 1 + 8) + 8 + GUARD_LEN;

    /// A track's state: main, recovery, or an active device branch.
    fn get_track(&self, t: u8) -> Option<Track> {
        match t {
            fr::TRACK_MAIN => Some(self.main),
            fr::TRACK_RECOVERY => Some(self.rec),
            _ => guard::device_of(t).and_then(|d| guard::View(&self.guard).device(d)).map(|(i, j, root)| Track { i, j, root }),
        }
    }
    fn set_track(&mut self, t: u8, tr: Track) {
        match t {
            fr::TRACK_MAIN => self.main = tr,
            fr::TRACK_RECOVERY => self.rec = tr,
            _ => if let Some(d) = guard::device_of(t) { guard::set_device(&mut self.guard, d, tr.i, tr.j, &tr.root) },
        }
    }
    /// The track whose attempt the open window belongs to.
    fn open_track(&self) -> u8 { if self.mode == MODE_RECOVERY { fr::TRACK_RECOVERY } else { guard::View(&self.guard).open_track() } }

    /// deposit(j), with the policy's deposit floor in place of d0 when it is higher.
    fn deposit(&self, j: u32) -> u64 {
        let mut p = self.params.core();
        let g = guard::View(&self.guard);
        if g.active() && g.d0() > p.d0 { p.d0 = g.d0(); }
        p.deposit(j)
    }

    fn require_current(&self, track: u8, i: u64, j: u32) -> Result<()> {
        require!(self.mode != MODE_FROZEN, E::Frozen);
        let ok = if self.mode == MODE_RECOVERY { track == fr::TRACK_RECOVERY } else { track != fr::TRACK_RECOVERY };
        require!(ok, E::WrongTrack);
        let t = self.get_track(track).ok_or(error!(E::WrongTrack))?;
        require!(t.i == i && t.j == j, E::NotCurrent);
        Ok(())
    }

    /// The state changes of an executed action, before anything it calls: sessions, guard settings, rotation.
    fn effects(&mut self, kind: &fr::Kind, track: u8, cell: u64) -> Result<()> {
        fn each<'k>(k: &'k fr::Kind, out: &mut Vec<&'k fr::Kind>) {
            match k {
                fr::Kind::Batch(v) => v.iter().for_each(|x| each(x, out)),
                fr::Kind::Solo(inner) | fr::Kind::Bound { inner, .. } => each(inner, out),
                k => out.push(k),
            }
        }
        let mut items = Vec::new();
        each(kind, &mut items);
        for k in &items {
            match k {
                fr::Kind::SessionGrant { key, expires_slot, cap } => {
                    require!(*key != [0; 32], E::BadAction);
                    self.session = Session { key: *key, expires_slot: *expires_slot, cap: *cap, spent: 0, scheme: SCHEME_ED25519, seq: self.session.seq };
                }
                fr::Kind::SessionGrantFalcon { pk_hash, expires_slot, cap } => {
                    require!(*pk_hash != [0; 32], E::BadAction);
                    self.session = Session { key: *pk_hash, expires_slot: *expires_slot, cap: *cap, spent: 0, scheme: SCHEME_FALCON512, seq: self.session.seq };
                }
                fr::Kind::SessionGrantWots { root, expires_slot, cap } => {
                    require!(*root != [0; 32], E::BadAction);
                    self.session = Session { key: *root, expires_slot: *expires_slot, cap: *cap, spent: 0, scheme: SCHEME_WOTS, seq: self.session.seq };
                    guard::set_wots(&mut self.guard, self.session.seq, track, cell);
                }
                fr::Kind::SessionRevoke => self.session = Session::ended(self.session.seq),
                // an heir waits at least as long as a recovery claim, so the owner has the same time to notice
                fr::Kind::SetHeir { wait, .. } => require!(*wait >= recovery_delay(&self.params.core()), E::BadAction),
                _ => {}
            }
        }
        guard::apply(&mut self.guard, kind).map_err(gerr)?;
        if let fr::Kind::Rotate { main_root, rec_root } = strip(kind) {
            self.main = Track { i: 0, j: 0, root: *main_root };
            self.rec = Track { i: 0, j: 0, root: *rec_root };
            self.epoch += 1;
            self.mode = MODE_MAIN;
            self.claim_at = 0;
            self.session = Session::ended(self.session.seq); // new keys: any session granted under the old ones ends
            guard::on_rotate(&mut self.guard, track == fr::TRACK_RECOVERY);
        }
        Ok(())
    }

    fn phase(&self, slot: u64) -> Phase {
        if self.open_at == NONE { return Phase::Idle; }
        let (d, r) = (self.params.dcom as u64, self.params.drev as u64);
        if slot <= self.open_at + d { Phase::Open } else if slot <= self.open_at + d + r { Phase::Reveal } else { Phase::Dead }
    }

    /// Deaths are applied lazily: an attempt past its reveal phase is retired, and its credential is never current
    /// again (Lemma B). Exhausting the main track moves to recovery; exhausting recovery freezes the account.
    fn advance(&mut self, slot: u64) {
        if self.mode == MODE_FROZEN || self.phase(slot) != Phase::Dead { return; }
        let a = self.params.core().attempts();
        let t = self.open_track();
        self.open_at = NONE;
        self.c_len = 0;
        if let Some(d) = guard::device_of(t) {
            // a device that runs out of attempts is ended; the account's own tracks are untouched
            if let Some((i, j, root)) = guard::View(&self.guard).device(d) {
                if (j as u64) + 1 >= a { guard::end_device(&mut self.guard, d); } else { guard::set_device(&mut self.guard, d, i, j + 1, &root); }
            }
            return;
        }
        let tr = if t == fr::TRACK_RECOVERY { &mut self.rec } else { &mut self.main };
        tr.j += 1;
        if tr.j as u64 >= a {
            self.mode = if t == fr::TRACK_MAIN { MODE_RECOVERY } else { MODE_FROZEN };
            if self.mode == MODE_RECOVERY { self.rec.j = fr::machine::enter_recovery(self.rec.j, a); }
            self.claim_at = 0;
        }
    }

    fn ctx(&self, program: &Pubkey, track: u8, i: u64, j: u32) -> fr::Ctx {
        let p = self.params.core();
        fr::Ctx { params_hash: p.hash(), cluster: p.cluster, program: program.to_bytes(), label: self.label, epoch: self.epoch, track, i, j }
    }
}

#[derive(PartialEq, Eq, Debug)]
pub enum Phase { Idle, Open, Reveal, Dead }

#[derive(Accounts)]
#[instruction(label: [u8; 32])]
pub struct Register<'info> {
    #[account(init, payer = payer, space = Vault::SPACE, seeds = [SEED, label.as_ref()], bump)]
    pub vault: Box<Account<'info, Vault>>,
    #[account(mut)]
    pub payer: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct Commit<'info> {
    #[account(mut, seeds = [SEED, vault.label.as_ref()], bump = vault.bump)]
    pub vault: Box<Account<'info, Vault>>,
    #[account(mut)]
    pub payer: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct Reveal<'info> {
    #[account(mut, seeds = [SEED, vault.label.as_ref()], bump = vault.bump)]
    pub vault: Box<Account<'info, Vault>>,
}

#[derive(Accounts)]
pub struct SessionTransfer<'info> {
    #[account(mut, seeds = [SEED, vault.label.as_ref()], bump = vault.bump)]
    pub vault: Box<Account<'info, Vault>>,
    pub session: Signer<'info>,
    /// CHECK: any destination; the session key chooses it within its budget
    #[account(mut)]
    pub to: UncheckedAccount<'info>,
}

#[derive(Accounts)]
pub struct SessionTransferFalcon<'info> {
    #[account(mut, seeds = [SEED, vault.label.as_ref()], bump = vault.bump)]
    pub vault: Box<Account<'info, Vault>>,
    /// CHECK: any destination; it is part of the signed message
    #[account(mut)]
    pub to: UncheckedAccount<'info>,
}

#[derive(Accounts)]
pub struct Migrate<'info> {
    /// CHECK: owner and discriminator are checked by hand, because an old vault does not deserialize as the new layout
    #[account(mut)]
    pub vault: UncheckedAccount<'info>,
    #[account(mut)]
    pub payer: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct Poke<'info> {
    #[account(mut, seeds = [SEED, vault.label.as_ref()], bump = vault.bump)]
    pub vault: Box<Account<'info, Vault>>,
}

#[derive(Accounts)]
pub struct HeirFinish<'info> {
    #[account(mut, seeds = [SEED, vault.label.as_ref()], bump = vault.bump)]
    pub vault: Box<Account<'info, Vault>>,
    /// CHECK: must be the heir the account named
    #[account(mut)]
    pub heir: UncheckedAccount<'info>,
}

#[error_code]
pub enum E {
    #[msg("parameters out of range")] BadParams,
    #[msg("account is frozen")] Frozen,
    #[msg("not the current track")] WrongTrack,
    #[msg("not the current cell and attempt")] NotCurrent,
    #[msg("the window for this attempt has closed")] WindowClosed,
    #[msg("this digest is already eligible")] Duplicate,
    #[msg("the window is full")] WindowFull,
    #[msg("not in the reveal phase")] NotRevealPhase,
    #[msg("the Merkle path has the wrong length")] BadPath,
    #[msg("credential does not match this attempt")] BadCredential,
    #[msg("no eligible digest opens to this action")] NotCommitted,
    #[msg("malformed or non-canonical action")] BadAction,
    #[msg("request already executed")] DuplicateRequest,
    #[msg("the recovery track may only rotate roots")] RecoveryOnlyRotates,
    #[msg("accounts do not match the committed action")] AccountsMismatch,
    #[msg("the account cannot pay that and stay rent-exempt")] Insufficient,
    #[msg("an action may not call this program")] NoReentry,
    #[msg("a finality witness is not a vote account, the Afterglow checkpoint or the epoch-stakes table")] NotAVoteAccount,
    #[msg("the close of this attempt is not yet provably final")] FinalityNotProven,
    #[msg("no session key, or not this one")] NoSession,
    #[msg("the session has expired")] SessionExpired,
    #[msg("the session's budget is spent")] SessionCap,
    #[msg("this session signature was already used, or is for a later transfer")] SessionReplay,
    #[msg("the Falcon session signature does not verify")] BadSessionSignature,
    #[msg("this action must be alone in its transaction, and the last account must be the instructions sysvar")] NotAlone,
    #[msg("a recovery claim is already pending")] ClaimPending,
    #[msg("no recovery claim is pending")] NoClaim,
    #[msg("the recovery claim's wait is not over")] ClaimNotDue,
    #[msg("the recovery key has no attempt to spare for a claim; rotate instead")] RecoveryExhausted,
    #[msg("an action is already held; it must execute or be vetoed first")] HoldBusy,
    #[msg("nothing is held, or these are not the held action's bytes")] NotHeld,
    #[msg("the held action's hold is not over")] NotMature,
    #[msg("the account is locked until the recovery key sets new keys")] Locked,
    #[msg("this value does not open the chain, or the chain is not set")] BadChain,
    #[msg("no heir is named, or no claim is pending")] NoHeir,
    #[msg("the heir's wait is not over")] HeirNotDue,
    #[msg("a balance changed outside the range the action committed to")] OutcomeOutOfBounds,
    #[msg("this key has no attempt to spare for a veto")] NoAttemptToSpare,
    #[msg("a call changed an account the vault controls beyond what the guard allows")] CallBrokeRule,
}

#[cfg(test)]
mod finality_tests {
    use super::vote_root;

    /// A V3 vote state: version 2, node and withdrawer keys, commission, n landed votes of 13 bytes, then root.
    fn v3(n: u64, root: Option<u64>) -> Vec<u8> {
        let mut d = 2u32.to_le_bytes().to_vec();
        d.extend_from_slice(&[7u8; 65]);
        d.extend_from_slice(&n.to_le_bytes());
        d.extend(std::iter::repeat(1u8).take(13 * n as usize));
        match root { Some(r) => { d.push(1); d.extend_from_slice(&r.to_le_bytes()); } None => d.push(0) }
        d.extend_from_slice(&[0u8; 64]); // what follows the root is never read
        d
    }

    #[test]
    fn reads_a_known_layout() {
        assert_eq!(vote_root(&v3(3, Some(123_456))), Some(123_456));
        assert_eq!(vote_root(&v3(0, Some(9))), Some(9));
        assert_eq!(vote_root(&v3(3, None)), None);
    }

    /// Fail closed: anything the parser does not know proves nothing, and the reveal waits for the fallback instead.
    /// This is how a layout change (SIMD-0772's post-quantum finality, or any new vote-state version) is met until the
    /// program learns it: slower, never unsafe.
    #[test]
    fn unknown_or_damaged_layouts_prove_nothing() {
        let mut d = v3(2, Some(50));
        d[..4].copy_from_slice(&4u32.to_le_bytes());
        assert_eq!(vote_root(&d), None, "an unknown version");
        d[..4].copy_from_slice(&0u32.to_le_bytes());
        assert_eq!(vote_root(&d), None, "the uninitialized version");
        let full = v3(2, Some(50));
        for cut in 0..4 + 65 + 8 + 26 + 9 { assert_eq!(vote_root(&full[..cut]), None, "truncated at {cut}"); }
        assert_eq!(vote_root(&v3(65, Some(50))), None, "more votes than a tower holds");
        assert_eq!(vote_root(&[]), None);
    }
}

#[cfg(test)]
mod cluster_tag_tests {
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn the_tags_are_the_hashes_of_their_names() {
        assert_eq!(<[u8; 32]>::from(Sha256::digest(b"solana-mainnet")), MAINNET_CLUSTER);
        assert_eq!(<[u8; 32]>::from(Sha256::digest(b"solana-localnet")), LOCALNET_CLUSTER);
    }

    #[test]
    fn only_a_test_build_gives_the_local_tag_its_short_wait() {
        let p = |cluster| fr::Params { cluster, a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };
        let short = if cfg!(feature = "mainnet") { RECOVERY_DELAY_SLOTS } else { LOCALNET_RECOVERY_DELAY_SLOTS };
        assert_eq!(recovery_delay(&p(LOCALNET_CLUSTER)), short);
        assert_eq!(recovery_delay(&p(MAINNET_CLUSTER)), RECOVERY_DELAY_SLOTS);
    }

    /// The serialized account, not just the hand-written SPACE: the guard's bytes land at GUARD_AT and the account is
    /// exactly SPACE long, as in programs/frccr-fast.
    #[test]
    fn guard_sits_where_the_fast_build_reads_it() {
        use anchor_lang::{AccountDeserialize, AccountSerialize};
        let mut raw = vec![0u8; Vault::SPACE];
        raw[..8].copy_from_slice(Vault::DISCRIMINATOR);
        let mut v = Vault::try_deserialize(&mut &raw[..]).unwrap();
        for (k, b) in v.guard.iter_mut().enumerate() { *b = (k % 251) as u8 + 1; }
        let mut out = Vec::new();
        v.try_serialize(&mut out).unwrap();
        assert_eq!(out.len(), Vault::SPACE);
        assert_eq!(out.len(), 1965);
        assert_eq!(&out[GUARD_AT..GUARD_AT + GUARD_LEN], &v.guard[..]);
        assert_eq!(&out[..8], Vault::DISCRIMINATOR);
        assert!(out[8..GUARD_AT].iter().all(|b| *b == 0), "nothing but the guard was set");
    }
}
