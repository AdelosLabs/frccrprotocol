//! The commit, wait and reveal loop for native hosts (FR-CCR.md section 2.4; the paper's Section 4.3, "The wallet").
//!
//! Every decision is `frccr_wallet::Wallet::decide`, recomputed from the chain on each step. This module only fetches
//! the two views that function needs, and turns its answer into transactions. Nothing here is state that safety
//! depends on: a step after a crash, on another device, or after any error starts again from the chain.
//!
//! Secret values and where they go:
//! - the device key: held inside `frccr_wallet::Wallet`, never read here;
//! - an attempt's secret `s`: leaves the wallet only in a `RevealOut`, which `decide` returns only when Rule D allows
//!   it (every finalized provider agrees the attempt has closed with our digest in it). This module puts it in the
//!   reveal instruction and nowhere else: not in a log, an error or a `Debug` string;
//! - the fee payer's ed25519 key: signs fees and deposits, and has no authority over the account.
//!
//! What a provider can do, and what stops it:
//! - lie about the latest view: at worst a wasted commit or a premature reveal attempt, which the program refuses;
//! - lie about the finalized view: Rule D needs every configured provider to return identical bytes, so one liar
//!   can only delay. With seal on, a secret released early finds the attempt's window already full;
//! - drop our transactions: the same signed bytes go to every provider, and each lost attempt raises the fee and
//!   moves sending to the next provider (the burn watch);
//! - send malformed replies: every reply is parsed into a fixed shape or refused, and no parse can panic;
//! - choose the vote witnesses: the program checks each one is a vote account, and an unhelpful choice only makes
//!   the reveal fail and retry.

use crate::ix;
use crate::rpc::{Account, Rpc};
use crate::sol::{self, b58, Ix, Pubkey};
use ed25519_dalek::SigningKey;
use frccr_core as fr;
use frccr_wallet::{decode_session, decode_vault, project, Decision, Phase, Session, Wallet, MODE_FROZEN, SCHEME_ED25519, SCHEME_FALCON512, SCHEME_WOTS};
use std::time::{Duration, Instant};

/// Account bytes and the slot they were read at.
type View = Option<(Vec<u8>, u64)>;
/// Called on each burned attempt, so the host can tell the owner in plain words.
pub type OnBurn = Box<dyn FnMut(&Burn) + Send>;
pub type OnStep = Box<dyn Fn(&Step) + Send>;

/// A request: what the owner asked for, and the 16-byte id the program records in `recent` once it executes.
#[derive(Clone, Debug)]
pub struct Request { pub id: [u8; 16], pub kind: fr::Kind }

impl Request {
    /// A request with a fresh random id, so that two requests for the same action are two actions.
    pub fn new(kind: fr::Kind) -> Self { Request { id: sol::random(), kind } }
}

/// The providers. `finals` must all agree before a secret is released (Rule D); give at least two, from different
/// operators. `also` receive the same signed bytes as `latest` (docs/REVEAL-TRANSACTION.md, rule 1).
pub struct Providers { pub latest: Rpc, pub finals: Vec<Rpc>, pub also: Vec<Rpc> }

pub struct Options {
    /// When this wallet opens a window, fill its other M - 1 places in the same transaction (docs/FREEZE-ECONOMICS.md).
    pub seal: bool,
    /// Starting priority fee, micro-lamports per compute unit.
    pub fee: u64,
    pub poll: Duration,
    /// Pass the three largest validators' vote accounts as the reveal's finality witness.
    pub witness: bool,
    /// Pay the fee payer back, in the reveal, for the deposits and fees it put up for this action: the action becomes
    /// a batch ending in a Tip bound by the commitment. The deposits went into the account, so the account ends up
    /// paying only the network fees, and a payer that serves many accounts (a relayer) is not drained by them.
    pub reimburse: bool,
    /// Also pass Afterglow's checkpoint and the epoch-stakes table as finality witnesses. On by default (devnet runs
    /// the quantum-strict release since 1 January 2027); off for an older program, which refuses them. Always on for
    /// a quantum-strict account.
    pub pq_witnesses: bool,
}

impl Default for Options {
    fn default() -> Self { Options { seal: true, fee: 0, poll: Duration::from_millis(400), witness: true, reimburse: false, pq_witnesses: true } }
}

/// What one step did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step { Done, Waiting, Committed, CommitFailed(String), Revealed, RevealFailed(String) }

/// A burned attempt: one that ended while this request was pending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Burn { pub burns: u32, pub i: u64, pub j: u32, pub fee: u64 }

/// The burn watch's fee schedule: the first burn sets 10,000 micro-lamports per compute unit, each further one doubles
/// it, up to 2,000,000 (2 lamports per compute unit; about 0.06 SOL on a 31,000-unit reveal).
const FEE_FIRST: u64 = 10_000;
const FEE_MAX: u64 = 2_000_000;

/// How far below the current cell `find_session` looks for the grant: 64 actions since the grant.
const SESSION_SCAN: u32 = 64;

/// Compute for a Falcon session transfer: measured at 210,000 to 238,000 units with crates/frccr-fnvrfy and a prepared
/// key (docs/BENCHMARKS.md; hash to point takes 8 or 9 Keccak permutations), so 300,000 leaves room. The priority fee
/// is paid on this figure, not on what is used.
const FALCON_CU: u32 = 300_000;
/// Compute budget of a Winternitz quick payment (WOTS_CU_MEASURED in docs/GUARD.md, with headroom).
const WOTS_CU: u32 = 150_000;
/// The compute asked for by an ordinary action sent as a version 1 transaction: a reveal under a 2^16 tree measured
/// about 25,000 CU, so 200,000 leaves room for a batch and the witnesses.
const V1_CU: u32 = 200_000;
/// A reveal whose action calls other programs (a swap through Jupiter and Whirlpool): the programs' code counts as
/// loaded data (Whirlpool alone is 10.5 MB, Jupiter 2.2 MB), and the route needs far more compute than a transfer.
const CPI_CU: u32 = 600_000;
const CPI_LOADED_DATA: u32 = 16 << 20;

/// Whether an action calls a program other than FR-CCR and the System program.
fn calls_out(kind: &fr::Kind) -> bool {
    match kind {
        fr::Kind::Invoke { .. } => true,
        fr::Kind::Batch(items) => items.iter().any(calls_out),
        fr::Kind::Bound { inner, .. } => calls_out(inner),
        _ => false,
    }
}
/// Solana's base fee per signature, in lamports.
const BASE_FEE: u64 = 5_000;
/// How often an unconfirmed transaction is sent again: two slots.
const RESEND: Duration = Duration::from_millis(800);

/// A live session key, derived from the owner's key. Deliberately not `Debug`: it holds a secret key.
pub enum SessionKey {
    Ed25519(SigningKey),
    /// Falcon-512: the encoded signing key, the encoded public key, and its prepared form (what a payment carries;
    /// the vault holds its hash).
    Falcon { sk: Vec<u8>, pk: Vec<u8>, prepared: Vec<u8> },
    /// Hash-only: the seed of a Winternitz tree and its levels (leaves first). The vault holds the root; one leaf
    /// signs one payment.
    Wots { seed: [u8; 32], tree: Vec<Vec<[u8; 32]>> },
}

impl Drop for SessionKey {
    fn drop(&mut self) {
        use zeroize::Zeroize as _;
        match self {
            SessionKey::Falcon { sk, .. } => sk.zeroize(),
            SessionKey::Wots { seed, .. } => seed.zeroize(),
            SessionKey::Ed25519(_) => {} // SigningKey zeroizes itself
        }
    }
}

/// The account as the app shows it (`Engine::status`).
#[derive(Clone, Debug)]
pub struct Status {
    pub lamports: u64,
    pub slot: u64,
    /// `MODE_MAIN`, `MODE_RECOVERY` or `MODE_FROZEN` (frccr_wallet).
    pub mode: u8,
    pub epoch: u32,
    pub main_cell: u64,
    pub recovery_cell: u64,
    /// The live session, if any.
    pub session: Option<Session>,
    /// The account predates sessions or recovery claims: `Engine::migrate` grows it.
    pub needs_migration: bool,
    /// A pending recovery claim: the slot it can finish at. The everyday key cancels it by acting (`cancel_claim`).
    pub claim_due: Option<u64>,
}

/// How long a recovery claim waits (programs/frccr RECOVERY_DELAY_SLOTS, and the local validator's shorter wait).
pub fn recovery_delay(p: &fr::Params) -> u64 {
    use sha2::{Digest as _, Sha256};
    let local: [u8; 32] = Sha256::digest(b"solana-localnet").into();
    if p.cluster == local { 30 } else { 1_512_000 }
}

/// The live session found on chain: its key, its fields, and the epoch it belongs to.
pub struct Live { pub key: SessionKey, pub session: Session, pub epoch: u32 }

/// The parameters to switch to, if the account on chain was registered with others than `mine`: `None` when they
/// already match (or the account does not decode yet), the account's own when every finalized provider agrees on them
/// under the same cluster tag, and an error (so nothing is committed) otherwise.
fn registered_params(mine: &fr::Params, latest: &[u8], fin: Option<&[u8]>) -> Result<Option<fr::Params>, String> {
    let Some(v) = decode_vault(latest) else { return Ok(None) };
    if v.params == *mine { return Ok(None); }
    match fin.and_then(decode_vault).map(|f| f.params).filter(|p| *p == v.params) {
        Some(p) if p.cluster == mine.cluster => Ok(Some(p)),
        Some(_) => Err("the account was registered on another cluster".into()),
        None => Err("the account's settings are not final on every provider yet: wait".into()),
    }
}

pub struct Engine {
    wallet: Wallet,
    payer: SigningKey,
    program: Pubkey,
    pub vault: Pubkey,
    net: Providers,
    opt: Options,
    fee: u64,
    burns: u32,
    seen: Option<((u32, u64), u32)>,
    votes: Option<(Instant, Vec<Pubkey>)>,
    pub on_burn: Option<OnBurn>,
    /// Called with each new step of a request as it happens, so a wallet can show real progress (committed, revealed,
    /// done) instead of a timer.
    pub on_step: Option<OnStep>,
    /// Set once the account is seen at the current layout: a layout only ever grows, so it is not read again.
    laid_out: std::cell::Cell<bool>,
    /// The cluster's genesis hash, once every finalized provider has given the same one (quantum-strict only).
    genesis: std::cell::Cell<Option<[u8; 32]>>,
    /// The last Winternitz tree built, by (epoch, track, cell). Only public values (one-time public keys and the
    /// levels above them); the seed that signs is derived again each time and never kept.
    wots_tree: std::cell::RefCell<Option<((u32, u8, u64), std::sync::Arc<Vec<Vec<[u8; 32]>>>)>>,
}

impl Engine {
    pub fn new(wallet: Wallet, payer: SigningKey, net: Providers, opt: Options) -> Result<Self, String> {
        if net.finals.is_empty() { return Err("Rule D needs at least one finalized provider".into()); }
        let program = wallet.program;
        let vault = ix::vault_address(&program, &wallet.label)?;
        let fee = opt.fee;
        Ok(Engine { wallet, payer, program, vault, net, opt, fee, burns: 0, seen: None, votes: None, on_burn: None, on_step: None, laid_out: std::cell::Cell::new(false), genesis: std::cell::Cell::new(None), wots_tree: std::cell::RefCell::new(None) })
    }

    pub fn payer(&self) -> Pubkey { self.payer.verifying_key().to_bytes() }
    /// The account this engine acts for.
    pub fn vault(&self) -> Pubkey { self.vault }
    pub fn providers(&self) -> &Providers { &self.net }

    /// The latest view (account bytes, current slot) and Rule D's view (bytes every finalized provider returned
    /// identically, the lowest slot among their answers), fetched from all providers at once. Under quantum-strict,
    /// each finalized provider reads the vault and Afterglow's checkpoint in one call (one bank), the checkpoint's bytes
    /// must agree too, and the third value is the slot it proves (docs/QUANTUM-STRICT.md); otherwise it is None.
    fn views(&self) -> Result<(View, View, Option<u64>), String> {
        let addr = b58(&self.vault);
        let strict = self.wallet.quantum_strict;
        let genesis = if strict { self.genesis()? } else { None };
        let latest_addr = b58(&frccr_core::afterglow::LATEST);
        let net = &self.net; // the threads borrow the providers only
        std::thread::scope(|sc| {
            let latest = sc.spawn(|| -> Result<_, String> {
                let a = net.latest.account(&addr, "confirmed")?;
                let slot = net.latest.slot("processed")?;
                Ok(a.map(|a| (a.data, slot)))
            });
            let finals: Vec<_> = net.finals.iter().map(|r| {
                let (addr, la) = (&addr, &latest_addr);
                sc.spawn(move || -> Result<(Option<Account>, Option<Account>), String> {
                    if strict { let (v, c, _) = r.accounts2(addr, la, "finalized")?; Ok((v, c)) } else { Ok((r.account(addr, "finalized")?, None)) }
                })
            }).collect();
            let latest = latest.join().map_err(|_| "a provider thread panicked".to_string())??;
            let answers = finals.into_iter().map(|h| h.join().map_err(|_| "a provider thread panicked".to_string())?)
                .collect::<Result<Vec<_>, String>>()?;
            let pq = if strict { checkpoint(answers.iter().map(|(_, c)| c.as_ref()), genesis.as_ref()) } else { None };
            Ok((latest, agree(answers.into_iter().map(|(v, _)| v).collect()), pq))
        })
    }

    /// The genesis hash every finalized provider agrees on, fetched once; None while they disagree.
    fn genesis(&self) -> Result<Option<[u8; 32]>, String> {
        if let Some(g) = self.genesis.get() { return Ok(Some(g)); }
        let gs = self.net.finals.iter().map(|r| r.genesis()).collect::<Result<Vec<_>, String>>()?;
        let Some(first) = gs.first() else { return Ok(None) };
        if gs.iter().any(|x| x != first) { return Ok(None); }
        let g = sol::pubkey(first)?;
        self.genesis.set(Some(g));
        Ok(Some(g))
    }

    /// The reveal's finality witnesses (docs/QUANTUM-STRICT.md), refreshed each minute: Afterglow's checkpoint when it
    /// exists and is Afterglow's; with the epoch-stakes table for the current epoch, the table and its largest vote
    /// accounts until they hold half the stake (at most 24); otherwise the three largest validators' vote accounts.
    /// An account that does not exist is never passed, since the program refuses it.
    fn witnesses(&mut self) -> Result<Vec<Pubkey>, String> {
        use frccr_core::{afterglow as ag, finality as fin};
        if !self.opt.witness { return Ok(vec![]); }
        if let Some((t, v)) = &self.votes { if t.elapsed() < Duration::from_secs(60) { return Ok(v.clone()); } }
        if !(self.opt.pq_witnesses || self.wallet.params.strict()) {
            let v = self.net.latest.top_votes(3)?.iter().map(|s| sol::pubkey(s)).collect::<Result<Vec<_>, _>>()?;
            self.votes = Some((Instant::now(), v.clone()));
            return Ok(v);
        }
        let (cp, tb, _) = self.net.latest.accounts2(&b58(&ag::LATEST), &b58(&fin::STAKES_CURRENT), "confirmed")?;
        let mut v = Vec::new();
        if cp.is_some_and(|a| a.owner == b58(&ag::PROGRAM)) { v.push(ag::LATEST); }
        let epoch = self.net.latest.epoch()?;
        let table = tb.filter(|a| a.owner == b58(&fin::STAKES_PROGRAM));
        match table.as_ref().and_then(|a| fin::Stakes::parse(&a.data)).filter(|t| t.epoch == epoch) {
            Some(t) => {
                v.push(fin::STAKES_CURRENT);
                let mut sum: u128 = 0;
                for (key, stake) in t.largest().take(24) {
                    if sum * 2 >= t.total as u128 { break; }
                    sum += stake as u128;
                    v.push(key);
                }
            }
            None => v.extend(self.net.latest.top_votes(3)?.iter().map(|s| sol::pubkey(s)).collect::<Result<Vec<_>, _>>()?),
        }
        self.votes = Some((Instant::now(), v.clone()));
        Ok(v)
    }

    /// Sign once and send the same bytes through every provider, then wait for the primary to confirm. One signature
    /// means it can execute at most once, however many providers carry it.
    fn send(&self, ixs: Vec<Ix>) -> Result<String, String> { self.send_with(ixs, &[], false) }

    /// `send` with signers besides the fee payer (a session key).
    fn send_signed(&self, ixs: Vec<Ix>, extra: &[&SigningKey]) -> Result<String, String> { self.send_with(ixs, extra, false) }

    /// `send`; `heavy` gives a version 1 transaction the budget of an action that calls other programs.
    fn send_with(&self, ixs: Vec<Ix>, extra: &[&SigningKey], heavy: bool) -> Result<String, String> {
        let mut all = Vec::with_capacity(ixs.len() + 1);
        if self.fee > 0 { all.push(ix::cu_price(self.fee)); }
        all.extend(ixs);
        let bh = self.net.latest.blockhash()?;
        let mut signers = vec![&self.payer];
        signers.extend_from_slice(extra);
        match sol::transaction(&signers, &all, &bh) {
            Ok((tx, sig)) => self.broadcast(&tx, &sig),
            // A reveal with a long path (a flat tree of height 16 carries 768 bytes, a banded tree's late attempts up
            // to 1,488) outgrows the 1,232-byte legacy packet: send it as a version 1 transaction (SIMD-0385, up to
            // 4,096 bytes), same instructions. A banded reveal at attempt 0 fits the legacy packet.
            Err(e) if e.contains("1232-byte limit") => {
                let (cu, data) = if heavy { (CPI_CU, CPI_LOADED_DATA) } else { (V1_CU, 1_000_000) };
                let fee = self.fee.checked_mul(u64::from(cu)).map(|x| x.div_ceil(1_000_000)).ok_or("fee overflows")?;
                let budget = sol::Budget { compute_units: Some(cu), loaded_data: Some(data),
                                           priority_fee_lamports: (fee > 0).then_some(fee), heap: None };
                let body: Vec<Ix> = all.into_iter().skip(usize::from(self.fee > 0)).collect();
                let (tx, sig) = sol::transaction_v1(&signers, &body, &bh, &budget)?;
                self.broadcast(&tx, &sig)
            }
            Err(e) => Err(e),
        }
    }

    /// A version 1 transaction (the Falcon fast path, about 2 KB). Its budget is in the message: compute for the
    /// Falcon verification, loaded data for the program, and the priority fee converted to lamports.
    fn send_v1(&self, ixs: Vec<Ix>, cu: u32) -> Result<String, String> {
        let fee = self.fee.checked_mul(u64::from(cu)).map(|x| x.div_ceil(1_000_000)).ok_or("fee overflows")?;
        let budget = sol::Budget { compute_units: Some(cu), loaded_data: Some(1_000_000),
                                   priority_fee_lamports: (fee > 0).then_some(fee), heap: None };
        let bh = self.net.latest.blockhash()?;
        let (tx, sig) = sol::transaction_v1(&[&self.payer], &ixs, &bh, &budget)?;
        self.broadcast(&tx, &sig)
    }

    /// Send the same signed bytes through every provider, and again every two slots until the primary confirms, so
    /// every leader of a commit window receives it: a leader that leaves it out then gives up its tip, which is what
    /// prices censorship (docs/FREEZE-ECONOMICS.md, bribe markets). Resending identical bytes cannot run it twice.
    fn broadcast(&self, tx: &[u8], sig: &[u8; 64]) -> Result<String, String> {
        let sig = b58(sig);
        let net = &self.net;
        let send_all = || std::thread::scope(|sc| {
            for r in &net.also { sc.spawn(move || { let _ = r.send(tx); }); }
            net.latest.send(tx)
        });
        if let Err(e) = send_all() { if self.net.also.is_empty() { return Err(e); } }
        let deadline = Instant::now() + Duration::from_secs(45);
        let mut next_send = Instant::now() + RESEND;
        while Instant::now() < deadline {
            match self.net.latest.status(&sig) {
                Ok(Some(Ok(()))) => return Ok(sig),
                Ok(Some(Err(e))) => return Err(format!("failed on chain: {e}")),
                Ok(None) | Err(_) => {
                    if Instant::now() >= next_send { let _ = send_all(); next_send = Instant::now() + RESEND; }
                    std::thread::sleep(Duration::from_millis(250));
                }
            }
        }
        Err("not confirmed within 45 s".into())
    }

    /// The burn watch. An attempt of the current cell that ends while the request is pending was spent without it:
    /// by commitments that filled the window, by leaders that kept ours out, or by a reveal that failed. Each one
    /// raises the fee and moves sending to the next provider.
    fn watch(&mut self, epoch: u32, i: u64, j: u32) {
        let cell = (epoch, i);
        let before = self.seen.replace((cell, j));
        let Some((was, wj)) = before else { return };
        if was != cell || j <= wj { return; }
        self.burns = self.burns.saturating_add(j - wj);
        self.fee = self.fee.saturating_mul(2).clamp(FEE_FIRST, FEE_MAX);
        if !self.net.also.is_empty() {
            let next = self.net.also.remove(0);
            let old = std::mem::replace(&mut self.net.latest, next);
            self.net.also.push(old);
        }
        let b = Burn { burns: self.burns, i, j, fee: self.fee };
        if let Some(f) = self.on_burn.as_mut() { f(&b); }
    }

    /// An account keeps the parameters it was registered with; the wallet's defaults only shape new accounts. When the
    /// account on chain carries other parameters (made under older defaults, say flat instead of banded), take them, but
    /// only from the finalized view every provider agrees on and only under the same cluster tag. Until then nothing is
    /// committed: a commitment under the wrong parameter hash can never be revealed and would burn a paid attempt.
    fn match_params(&mut self, latest: &[u8], fin: Option<&[u8]>) -> Result<(), String> {
        if let Some(p) = registered_params(&self.wallet.params, latest, fin)? { self.wallet.set_params(p); }
        Ok(())
    }

    /// `match_params` outside a request: for reads and actions that build trees before any `step`.
    pub fn sync_params(&mut self) -> Result<(), String> {
        let (latest, fin, _) = self.views()?;
        match latest {
            Some((lb, _)) => self.match_params(&lb, fin.as_ref().map(|(b, _)| b.as_slice())),
            None => Ok(()),
        }
    }

    /// One decision from the chain as it is now.
    pub fn step(&mut self, req: &Request, next: Option<&Request>) -> Result<Step, String> {
        let t0 = Instant::now();
        let (latest, fin, pq) = self.views()?;
        trace(t0, "  views", "");
        let Some((lbytes, slot)) = latest else { return Ok(Step::Waiting) };
        self.match_params(&lbytes, fin.as_ref().map(|(b, _)| b.as_slice()))?;
        let kind = req.kind.encode();
        let fin_ref = fin.as_ref().map(|(b, f)| (b.as_slice(), *f));
        let decision = self.wallet.decide_pq(req.id, &kind, (&lbytes, slot), fin_ref, pq).map_err(|e| format!("wallet: {e}"))?;

        // the projected account: for the burn watch and for seal, never for a decision
        let t = decode_vault(&lbytes).map(|v| project(&v, slot));
        if let Some(t) = &t {
            let cur = if self.wallet.track == fr::TRACK_RECOVERY { t.v.rec } else { t.v.main };
            if t.v.mode != MODE_FROZEN && t.track == self.wallet.track && !t.v.recent.contains(&req.id) {
                self.watch(t.v.epoch, cur.i, cur.j);
            }
        }

        let (commit, reveal) = match decision {
            Decision::Done => { self.fee = self.opt.fee; return Ok(Step::Done); }
            Decision::Wait => return Ok(Step::Waiting),
            Decision::Act { commit, reveal } => (commit, reveal),
        };
        let payer = self.payer();
        let mut out = Step::Waiting;
        if let Some(c) = commit {
            let mut ixs = vec![ix::commit(&self.program, &self.vault, &payer, c.track, c.i, c.j, &c.digest)];
            let opening = t.as_ref().is_some_and(|t| t.phase == Phase::Idle);
            if self.opt.seal && opening {
                let m = t.as_ref().map_or(1, |t| t.v.params.m);
                for _ in 1..m { ixs.push(ix::commit(&self.program, &self.vault, &payer, c.track, c.i, c.j, &sol::random())); }
            }
            trace(t0, "  commit built", "");
            out = match self.send(ixs) { Ok(_) => Step::Committed, Err(e) => Step::CommitFailed(e) };
            trace(t0, "  commit sent", "");
        }
        if let Some(r) = reveal {
            let votes = self.witnesses()?;
            let mut ixs = vec![ix::reveal(&self.program, &self.vault, r.track, r.i, r.j, &r.secret, &r.head, &r.path,
                                          &r.action, &ix::remaining(&req.kind, &payer), &votes)?];
            // pipelining: the next request's commitment for cell i+1 rides with this reveal
            if let Some(n) = next {
                if let Some(c) = self.wallet.next_commit(&r, n.id, &n.kind.encode()).map_err(|e| format!("wallet: {e:?}"))? {
                    ixs.push(ix::commit(&self.program, &self.vault, &payer, c.track, c.i, c.j, &c.digest));
                }
            }
            out = match self.send_with(ixs, &[], calls_out(&req.kind)) { Ok(_) => Step::Revealed, Err(e) => Step::RevealFailed(e) };
        }
        Ok(out)
    }

    /// The account as the latest provider has it now, projected to the current slot (a due death applied).
    fn now(&self) -> Result<(Vec<u8>, u64, frccr_wallet::Projected), String> {
        let a = self.net.latest.account(&b58(&self.vault), "confirmed")?.ok_or("the account does not exist")?;
        let slot = self.net.latest.slot("processed")?;
        let v = decode_vault(&a.data).ok_or("the account does not decode")?;
        Ok((a.data, slot, project(&v, slot)))
    }

    /// Session key number `n` of `epoch` for `scheme`, derived from the owner's key (`Wallet::session_seed`).
    fn session_key(&self, scheme: u8, epoch: u32, n: u32) -> SessionKey {
        if scheme == SCHEME_WOTS { return self.wots_key(epoch, fr::TRACK_MAIN, u64::from(n)); }
        let seed = self.wallet.session_seed(scheme, epoch, n);
        if scheme == SCHEME_FALCON512 {
            let (sk, pk) = frccr_falcon::keypair(&seed);
            let prepared = frccr_falcon::prepare(&pk).expect("invariant: a generated key decodes");
            return SessionKey::Falcon { sk, pk, prepared };
        }
        let (secret, _) = seed.split_first_chunk::<32>().expect("invariant: a digest has 48 bytes");
        SessionKey::Ed25519(SigningKey::from_bytes(secret))
    }

    /// The Winternitz session granted at (epoch, track, cell). Building the tree is about a million hashes, so it is
    /// built only for the one cell the vault names (guard `wots_cell`).
    fn wots_key(&self, epoch: u32, track: u8, cell: u64) -> SessionKey {
        let seed = self.wallet.wots_seed(epoch, track, cell);
        let at = (epoch, track, cell);
        let cached = self.wots_tree.borrow().as_ref().filter(|(k, _)| *k == at).map(|(_, t)| t.clone());
        // about 0.4 s in a release build: built once a session, not once a payment
        let tree = cached.unwrap_or_else(|| {
            let t = std::sync::Arc::new(fr::guard::wots::tree(&seed, &self.wallet.label, epoch));
            *self.wots_tree.borrow_mut() = Some((at, t.clone()));
            t
        });
        SessionKey::Wots { seed, tree: (*tree).clone() }
    }

    /// What the vault stores for a session key: the Ed25519 public key, or the hash of the prepared Falcon key.
    fn granted_as(k: &SessionKey) -> [u8; 32] {
        match k {
            SessionKey::Ed25519(sk) => sk.verifying_key().to_bytes(),
            SessionKey::Falcon { prepared, .. } => fr::falcon_key_hash(prepared),
            SessionKey::Wots { tree, .. } => fr::guard::wots::root(tree),
        }
    }

    /// Grant a session key of `scheme` (`SCHEME_ED25519` or `SCHEME_FALCON512`) `cap` lamports for `lifetime` slots,
    /// through the hash-only key (commit, wait, reveal). The key is number n = the current main cell, so every device
    /// can derive it again.
    pub fn grant_session(&mut self, scheme: u8, cap: u64, lifetime: u64, timeout: Duration) -> Result<Outcome, String> {
        if self.wallet.track != fr::TRACK_MAIN { return Err("sessions are granted on the main track".into()); }
        let (_, slot, t) = self.now()?;
        let n = u32::try_from(t.v.main.i).map_err(|_| "cell index above 2^32")?;
        let granted = Self::granted_as(&self.session_key(scheme, t.v.epoch, n));
        let expires_slot = slot.checked_add(lifetime).ok_or("expiry overflows")?;
        let kind = match scheme {
            SCHEME_ED25519 => fr::Kind::SessionGrant { key: granted, expires_slot, cap },
            SCHEME_FALCON512 => fr::Kind::SessionGrantFalcon { pk_hash: granted, expires_slot, cap },
            SCHEME_WOTS => fr::Kind::SessionGrantWots { root: granted, expires_slot, cap },
            _ => return Err("unknown session scheme".into()),
        };
        Ok(self.run(&Request::new(kind), None, timeout))
    }

    /// The live session and its key, found by deriving keys for the cells below the current one until one matches
    /// the vault (the grant was one of the last few actions). None if no live session is ours.
    pub fn find_session(&self) -> Result<Option<Live>, String> {
        let (bytes, _, t) = self.now()?;
        let Some(s) = decode_session(&bytes) else { return Err("the account predates sessions: migrate it first".into()) };
        if !s.live() { return Ok(None); }
        if s.scheme == SCHEME_WOTS {
            // the guard names the granting cell, so there is one tree to build, not a scan
            let g = frccr_wallet::alarms::guard_region(&bytes).ok_or("the account predates the guard: migrate it first")?;
            let (track, cell) = fr::guard::View(g).wots_cell();
            let key = self.wots_key(t.v.epoch, track, cell);
            return Ok((Self::granted_as(&key) == s.key).then_some(Live { key, session: s, epoch: t.v.epoch }));
        }
        let top = u32::try_from(t.v.main.i).unwrap_or(u32::MAX);
        for n in (top.saturating_sub(SESSION_SCAN)..=top).rev() {
            let key = self.session_key(s.scheme, t.v.epoch, n);
            if Self::granted_as(&key) == s.key { return Ok(Some(Live { key, session: s, epoch: t.v.epoch })); }
        }
        Ok(None)
    }

    /// Pay through the live session key in one transaction. Refused here, before sending, when the session has
    /// expired or the amount would pass its cap, so the holder gets a plain reason instead of an error code.
    pub fn session_pay(&self, to: &Pubkey, lamports: u64) -> Result<String, String> {
        let live = self.find_session()?.ok_or("no live session key for this account")?;
        let s = live.session;
        let slot = self.net.latest.slot("processed")?;
        if slot > s.expires_slot { return Err(format!("the session expired at slot {}", s.expires_slot)); }
        let left = s.cap.saturating_sub(s.spent);
        if lamports > left { return Err(format!("the session has {left} lamports left of its {} cap", s.cap)); }
        match &live.key {
            SessionKey::Ed25519(k) => {
                let ix = ix::session_transfer(&self.program, &self.vault, &k.verifying_key().to_bytes(), to, lamports);
                self.send_signed(vec![ix], &[k])
            }
            SessionKey::Falcon { sk, prepared, .. } => {
                // the counter in the message is the vault's: a signature is good for exactly one transfer
                let msg = fr::falcon_session_msg(&self.program, &self.wallet.label, live.epoch, s.seq, to, lamports);
                let sig = frccr_falcon::sign(sk, &msg, &sol::random::<32>()).ok_or("the Falcon key does not decode")?;
                self.send_v1(vec![ix::session_transfer_falcon(&self.program, &self.vault, to, lamports, s.seq, prepared, &sig)?], FALCON_CU)
            }
            SessionKey::Wots { seed, tree } => {
                let (bytes, _, _) = self.now()?;
                let g = frccr_wallet::alarms::guard_region(&bytes).ok_or("the account predates the guard")?;
                let leaf = s.seq.checked_sub(fr::guard::View(g).wots_base()).filter(|l| *l < 1 << fr::guard::WOTS_HEIGHT)
                    .ok_or("every one-time key of this session is used: grant a new one")?;
                let leaf = u32::try_from(leaf).map_err(|_| "leaf out of range")?;
                let msg = fr::guard::wots_msg(&self.program, &self.wallet.label, live.epoch, s.seq, to, lamports);
                let sig = fr::guard::wots::sign(seed, &self.wallet.label, live.epoch, leaf, &msg);
                let path = fr::guard::wots::path(tree, leaf);
                self.send_v1(vec![ix::session_transfer_wots(&self.program, &self.vault, to, lamports, s.seq, &sig, &path)?], WOTS_CU)
            }
        }
    }

    /// The account's history above `until` (a signature already shown), newest first, in the holder's terms.
    pub fn history(&self, limit: usize, until: Option<&str>) -> Result<Vec<crate::history::Entry>, String> {
        crate::history::read(&self.net.latest, &self.program, &self.vault, limit, until)
    }

    /// What the next action will pay back its fee payer when `reimburse` is on (0 when off): the deposits of one window
    /// at the current attempt (the opening commitment pays M, a sealed window M - 1 more) plus two base fees and the
    /// priority fee of each transaction. An action whose attempt is burned retries at the payer's cost.
    pub fn reimbursement(&self) -> Result<u64, String> {
        if !self.opt.reimburse { return Ok(0); }
        let (_, _, t) = self.now()?;
        let p = &t.v.params;
        let cur = if self.wallet.track == fr::TRACK_RECOVERY { t.v.rec } else { t.v.main };
        let d = p.deposit(cur.j);
        let m = u64::from(p.m);
        let count = if self.opt.seal { 2 * m - 1 } else { m };
        let prio = self.fee.saturating_mul(u64::from(V1_CU)).div_ceil(1_000_000);
        Ok(d.saturating_mul(count).saturating_add(2 * (BASE_FEE + prio)))
    }

    /// The request as it is committed: with the payer's reimbursement appended when `reimburse` is on. A key rotation
    /// cannot carry one (the program executes Rotate only on its own), nor can a recovery action.
    fn with_reimbursement(&self, req: &Request) -> Result<Request, String> {
        let owed = self.reimbursement()?;
        if owed == 0 || self.wallet.track == fr::TRACK_RECOVERY { return Ok(req.clone()); }
        let kind = match &req.kind {
            fr::Kind::Rotate { .. } | fr::Kind::Solo(_) => return Ok(req.clone()),
            // a full batch has no room for the tip: it goes out unchanged, and its payer is not paid back
            fr::Kind::Batch(items) if items.len() >= fr::MAX_BATCH => return Ok(req.clone()),
            fr::Kind::Batch(items) => { let mut v = items.clone(); v.push(fr::Kind::Tip { lamports: owed }); fr::Kind::Batch(v) }
            // a bound action keeps its bound outermost (the program refuses one inside a batch): the tip goes last in its
            // batch, and the account's SOL floor drops by exactly the tip
            fr::Kind::Bound { expect, inner } => {
                let mut v = match inner.as_ref() { fr::Kind::Batch(items) => items.clone(), k => vec![k.clone()] };
                if v.len() >= fr::MAX_BATCH { return Ok(req.clone()); }
                v.push(fr::Kind::Tip { lamports: owed });
                let tip = i64::try_from(owed).map_err(|_| "tip too large")?;
                let expect = expect.iter().map(|e| {
                    let mut e = e.clone();
                    if e.account == self.vault && e.what == fr::EXPECT_LAMPORTS { e.min = e.min.saturating_sub(tip); }
                    e
                }).collect();
                fr::Kind::Bound { expect, inner: Box::new(fr::Kind::Batch(v)) }
            }
            k => fr::Kind::Batch(vec![k.clone(), fr::Kind::Tip { lamports: owed }]),
        };
        Ok(Request { id: req.id, kind })
    }

    /// What the app shows: balance, mode, epoch, the next cell of each track, and the session. Read from the latest
    /// provider and projected to the current slot, so a due death already counts.
/// The quick-pay scheme this account supports best: hash-only when the program that holds it has the guard (its
    /// vaults carry the guard region), Falcon-512 on an older program.
    pub fn quick_scheme(&self) -> Result<u8, String> {
        let (bytes, _, _) = self.now()?;
        Ok(if frccr_wallet::alarms::guard_region(&bytes).is_some() { SCHEME_WOTS } else { SCHEME_FALCON512 })
    }

    /// What needs the holder's attention on this account now (frccr_wallet::alarms). `mine`: the action bytes this
    /// device sent, so a held action it made is not raised as someone else's.
    pub fn alarms(&self, mine: &[Vec<u8>]) -> Result<Vec<frccr_wallet::alarms::Alarm>, String> {
        let (bytes, _, _) = self.now()?;
        Ok(frccr_wallet::alarms::alarms(&bytes, mine))
    }

    pub fn status(&self) -> Result<Status, String> {
        let (bytes, slot, t) = self.now()?;
        let lamports = self.net.latest.balance(&b58(&self.vault))?;
        let claim = frccr_wallet::decode_claim(&bytes);
        Ok(Status { lamports, slot, mode: t.v.mode, epoch: t.v.epoch, main_cell: t.v.main.i, recovery_cell: t.v.rec.i,
                    session: decode_session(&bytes).filter(Session::live), needs_migration: claim.is_none(),
                    claim_due: claim.filter(|&c| c != 0 && t.v.mode == frccr_wallet::MODE_MAIN).map(|c| c.saturating_add(recovery_delay(&t.v.params))) })
    }

    /// Whether this engine's key still opens the account: its tree for the current key set and cell has the root the
    /// account holds. False once the keys were changed elsewhere (a rotation from another device, or a recovery).
    /// The tree is cached per key set and cell, so calling this on every read costs one tree build per action.
    pub fn key_current(&mut self) -> Result<bool, String> {
        self.sync_params()?;
        let (_, _, t) = self.now()?;
        let tr = if self.wallet.track == fr::TRACK_RECOVERY { t.v.rec } else { t.v.main };
        Ok(self.wallet.root(t.v.epoch, tr.i).map_err(|e| e.to_string())? == tr.root)
    }

    /// Start a recovery claim with this engine's recovery key (an engine built on the recovery track). The account
    /// moves to its recovery track once the wait is over (`finish_claim`), unless the everyday key acts first.
    pub fn start_claim(&mut self) -> Result<String, String> {
        self.sync_params()?;
        if self.wallet.track != fr::TRACK_RECOVERY { return Err("only the recovery key can start a claim".into()); }
        let (epoch, i, j) = self.bare_recovery()?;
        let (s, hd, path) = self.wallet.claim_parts(epoch, i, j).map_err(|e| e.to_string())?;
        self.send(vec![ix::recovery_claim(&self.program, &self.vault, i, j, &s, &hd, &path)?])
    }

    /// Rule D for bare reveals. A bare recovery reveal (a claim or a recovery-key veto) publishes its secret when it is
    /// sent, whether or not it lands, so the engine sends one only when Rule D's finalized view, identical across every
    /// provider, shows the account in main mode, no claim pending, and two recovery attempts after the current one
    /// (`frccr_core::machine::bare_spare`). The exposed attempt is then never above the program's current one, and
    /// every way into recovery mode skips past it. Returns the epoch, cell and attempt to reveal.
    fn bare_recovery(&self) -> Result<(u32, u64, u32), String> {
        let (_, fin, _) = self.views()?;
        let (bytes, f) = fin.ok_or("the providers do not agree on the finalized account yet: wait")?;
        let v = decode_vault(&bytes).ok_or("the account does not decode")?;
        let t = project(&v, f);
        if t.v.mode != frccr_wallet::MODE_MAIN { return Err("the account is not on its main track".into()); }
        match frccr_wallet::decode_claim(&bytes) {
            None => return Err("the account predates recovery claims: migrate it first".into()),
            Some(c) if c != 0 => return Err("a recovery claim is pending: finish or cancel it first".into()),
            Some(_) => {}
        }
        if !fr::machine::bare_spare(t.v.rec.j, t.v.params.attempts()) {
            return Err("the recovery key has no attempt to spare: rotate to new keys instead".into());
        }
        Ok((t.v.epoch, t.v.rec.i, t.v.rec.j))
    }

    /// Veto with this device's key: the held action and any heir claim are cancelled, and from the recovery key the
    /// account locks until new keys are set. It retires the current attempt, so it is refused on a cell's last one.
    pub fn veto(&mut self) -> Result<String, String> {
        self.sync_params()?;
        let (bytes, _, t) = self.now()?;
        if t.v.mode != frccr_wallet::MODE_MAIN { return Err("the account is not on its main track".into()); }
        if frccr_wallet::alarms::guard_region(&bytes).is_none() { return Err("this account's program has no veto".into()); }
        if self.wallet.track != fr::TRACK_RECOVERY {
            // A main or device key vetoes with an action like any other, committed and revealed after finality. A bare
            // reveal of its credential could be withheld and reused under a commitment for a different action.
            let out = self.run(&Request::new(fr::Kind::Veto), None, Duration::from_secs(240));
            return if out.done { Ok("vetoed".into()) } else { Err(out.refused.map(String::from).unwrap_or_else(|| out.errors.join("; "))) };
        }
        let (epoch, i, j) = self.bare_recovery()?;
        let (s, hd, path) = self.wallet.claim_parts(epoch, i, j).map_err(|e| e.to_string())?;
        self.send(vec![ix::veto(&self.program, &self.vault, self.wallet.track, i, j, &s, &hd, &path)?])
    }

    /// The guard as the account holds it now, in the holder's terms; None for an account whose program has no guard.
    pub fn guard_info(&self) -> Result<Option<GuardInfo>, String> {
        let (bytes, slot, _) = self.now()?;
        let Some(g) = frccr_wallet::alarms::guard_region(&bytes) else { return Ok(None) };
        let v = fr::guard::View(g);
        Ok(Some(GuardInfo {
            slot, active: v.active(), locked: v.locked(), cap: v.cap(), window: v.window(), hold: v.hold(),
            spent: if v.win_start() != 0 && slot < v.win_start().saturating_add(v.window()) { v.win_spent() } else { 0 },
            held_mature: v.held().map(|h| h.1),
            d0: v.d0(), allow: v.allow().collect(),
            guardians: [v.guardian(0).map(|g| g.0), v.guardian(1).map(|g| g.0)],
            guardian_deposit: v.guard_deposit(),
            heir: v.heir().map(|(to, tip, _, wait, at)| (to, tip, wait, (at != 0).then_some(at.saturating_add(wait)))),
            duress: v.duress().map(|d| d.0),
        }))
    }

    /// The action now held on the account, with the bytes it was revealed with, found in the account's recent
    /// transactions (so any device can finish it, not only the one that asked). None when nothing is held, or the
    /// reveal is older than the last `limit` transactions.
    pub fn held_action(&self, limit: usize) -> Result<Option<(Vec<u8>, fr::Kind)>, String> {
        let (bytes, _, _) = self.now()?;
        let Some(g) = frccr_wallet::alarms::guard_region(&bytes) else { return Ok(None) };
        let Some((digest, _, _)) = fr::guard::View(g).held() else { return Ok(None) };
        for s in self.net.latest.signatures(&b58(&self.vault), limit, None)?.iter().filter(|s| s.err.is_none()) {
            let Some(tx) = self.net.latest.transaction(&s.signature)? else { continue };
            for a in crate::history::revealed_actions(&tx, &self.program) {
                if fr::guard::held_digest(&a) == digest {
                    let kind = fr::Action::decode(&a).map_err(|e| format!("the held action does not decode: {e:?}"))?.kind;
                    return Ok(Some((a, kind)));
                }
            }
        }
        Ok(None)
    }

    /// Execute the held action once its hold is over. Refused by the program before then, and after any veto.
    pub fn execute_held(&self) -> Result<String, String> {
        let (action, kind) = self.held_action(60)?.ok_or("nothing is waiting, or it is too old to find")?;
        self.send_with(vec![ix::execute_held(&self.program, &self.vault, &action, &ix::remaining(&kind, &self.payer()))?], &[], calls_out(&kind))
    }

    /// Use a code someone gave this holder: a guardian's or the duress code stops what is held on `code`'s account
    /// (a guardian pays that account its veto deposit from this engine's payer); an heir's starts or finishes the
    /// heir's claim. The credential is the chain's next value, read from the account's count of uses.
    pub fn use_code(&self, code: &frccr_wallet::codes::Code) -> Result<String, String> {
        use frccr_wallet::codes::Role;
        let a = self.net.latest.account(&b58(&code.vault), "confirmed")?.ok_or("that account does not exist")?;
        let g = frccr_wallet::alarms::guard_region(&a.data).ok_or("that account's program has no guard")?;
        let v = fr::guard::View(g);
        let (tip, uses) = match code.role {
            Role::Guardian(k) => v.guardian(usize::from(k)),
            Role::Duress => v.duress(),
            Role::Heir => v.heir().map(|(_, tip, uses, _, _)| (tip, uses)),
        }.ok_or("this code is no longer named on that account")?;
        if fr::guard::chain_tip(&code.seed) != tip { return Err("this code is no longer named on that account".into()); }
        let x = fr::guard::chain_credential(&code.seed, uses).ok_or("this code has been used up")?;
        let ix = match code.role {
            Role::Guardian(k) => ix::veto_chain(&self.program, &code.vault, &self.payer(), k, &x),
            Role::Duress => ix::veto_chain(&self.program, &code.vault, &self.payer(), 2, &x),
            Role::Heir => match v.heir() {
                Some((to, _, _, _, at)) if at != 0 => ix::heir_finish(&self.program, &code.vault, &to),
                _ => ix::heir_claim(&self.program, &code.vault, &x),
            },
        };
        self.send(vec![ix])
    }

    /// The SPL tokens the account holds, under both token programs; empty token accounts are left out.
    pub fn tokens(&self) -> Result<Vec<crate::tokens::Holding>, String> {
        let mut out = Vec::new();
        for p in [crate::tokens::TOKEN, crate::tokens::TOKEN_2022] {
            let program = sol::pubkey(p)?;
            let reply = self.net.latest.token_accounts(&b58(&self.vault), p)?;
            out.extend(crate::tokens::parse_holdings(&reply, &program).into_iter().filter(|h| h.amount > 0));
        }
        Ok(out)
    }

    /// Send `amount` (the mint's smallest units) of the holding `h` to the wallet `to`: its associated token account is
    /// created first if needed, paid by the fee payer, then the account's hash-only key sends the tokens.
    pub fn send_token(&mut self, h: &crate::tokens::Holding, to: &Pubkey, amount: u64, timeout: Duration) -> Result<Outcome, String> {
        if amount == 0 || amount > h.amount { return Err("more than this account holds".into()); }
        let dest = crate::tokens::ata(to, &h.mint, &h.program).ok_or("no token account for that address")?;
        if self.net.latest.account(&b58(&dest), "confirmed")?.is_none() {
            let ix = crate::tokens::create_ata(&self.payer(), to, &h.mint, &h.program).ok_or("no token account for that address")?;
            self.send(vec![ix])?;
            let t0 = Instant::now();
            while self.net.latest.account(&b58(&dest), "confirmed")?.is_none() {
                if t0.elapsed() > Duration::from_secs(60) { return Err("the recipient's token account did not appear".into()); }
                std::thread::sleep(self.opt.poll);
            }
        }
        Ok(self.run(&Request::new(crate::tokens::send_kind(&self.vault, h, &dest, amount)), None, timeout))
    }

    /// Swap on the route of quote `q` (crate::swap): the token accounts it needs are created first by the fee payer,
    /// then the account's hash-only key commits to the route and reveals it, bound to the quote's outcome.
    pub fn swap(&mut self, fetch: crate::swap::Fetch, q: &crate::swap::Quote, timeout: Duration) -> Result<Outcome, String> {
        self.sync_params()?;
        let route = crate::swap::route(fetch, q, &self.vault).map_err(|e| format!("{e:?}"))?;
        let p = self.wallet.params;
        let path_len = (0..u32::try_from(p.attempts()).unwrap_or(u32::MAX)).filter_map(|j| p.path_len(j)).max().unwrap_or(0);
        let plan = crate::swap::action(q, &route, &self.vault, path_len).map_err(|e| format!("{e:?}"))?;
        let token = sol::pubkey(crate::tokens::TOKEN)?;
        for (a, mint) in crate::swap::needed_accounts(q, &self.vault) {
            if self.net.latest.account(&b58(&a), "confirmed")?.is_none() {
                let ix = crate::tokens::create_ata(&self.payer(), &self.vault, &mint, &token).ok_or("no token account for the account")?;
                self.send(vec![ix])?;
                let t0 = Instant::now();
                while self.net.latest.account(&b58(&a), "confirmed")?.is_none() {
                    if t0.elapsed() > Duration::from_secs(60) { return Err("a token account did not appear".into()); }
                    std::thread::sleep(self.opt.poll);
                }
            }
        }
        let swap = Request::new(plan.swap);
        if let Some(wrap) = plan.wrap {
            // the swap's commitment rides in the wrap's reveal, so the second action costs one reveal more, not a round
            let first = self.run(&Request::new(wrap), Some(&swap), timeout);
            if !first.done { return Ok(first); }
        }
        Ok(self.run(&swap, None, timeout))
    }

    /// Finish a claim whose wait is over. Anyone may send it; the app sends it for the holder.
    pub fn finish_claim(&self) -> Result<String, String> {
        self.send(vec![ix::recovery_finish(&self.program, &self.vault)])
    }

    /// Cancel a pending claim with the everyday key: any executed main-track action cancels it, so this runs a no-op.
    pub fn cancel_claim(&mut self, timeout: Duration) -> Result<Outcome, String> {
        if self.wallet.track != fr::TRACK_MAIN { return Err("only the everyday key can cancel a claim".into()); }
        Ok(self.run(&Request::new(fr::Kind::Noop), None, timeout))
    }

    /// Grow an account created before sessions existed to the current layout (programs/frccr `migrate`). The payer
    /// funds the extra rent. Nothing is sent when the account is already current; running it twice is harmless.
    pub fn migrate(&self) -> Result<Option<String>, String> {
        if self.laid_out.get() { return Ok(None); }
        if !self.status()?.needs_migration { self.laid_out.set(true); return Ok(None); }
        let sig = self.send(vec![ix::migrate(&self.program, &self.vault, &self.payer())])?;
        self.laid_out.set(true);
        Ok(Some(sig))
    }

    /// Replace both keys with `main` and `recovery`: a Rotate action under the current key moves the account to a
    /// new epoch whose roots come from the new keys. Run it from the main track to refresh keys, or from the
    /// recovery track after the main track was exhausted (the only thing recovery may do).
    ///
    /// The caller must store the new keys durably BEFORE calling, and keep them if this returns without `done`:
    /// the rotation may still land, and then only the new keys open the account. When it is done the engine works
    /// with the new main key on the main track.
    pub fn rotate(&mut self, main: fr::Key, recovery: fr::Key, timeout: Duration) -> Result<Outcome, String> {
        self.sync_params()?;
        let (_, _, t) = self.now()?;
        if t.v.mode == MODE_FROZEN { return Err("the account is frozen".into()); }
        if t.track != self.wallet.track {
            return Err(if t.track == fr::TRACK_RECOVERY { "the account is on its recovery track: only the recovery key can rotate it" }
                       else { "the account is on its main track: rotate with the main key" }.into());
        }
        let next = t.v.epoch.checked_add(1).ok_or("epoch overflow")?;
        let (label, params, program) = (self.wallet.label, self.wallet.params, self.wallet.program);
        let mut m = Wallet::new(main, label, fr::TRACK_MAIN, params, program);
        let mut r = Wallet::new(recovery, label, fr::TRACK_RECOVERY, params, program);
        let kind = fr::Kind::Rotate { main_root: m.root(next, 0).map_err(|e| e.to_string())?, rec_root: r.root(next, 0).map_err(|e| e.to_string())? };
        let o = self.run(&Request::new(kind), None, timeout);
        if o.done { self.wallet = m; }
        Ok(o)
    }

    /// A request this engine will not start, and why. On the recovery track only a rotation can execute
    /// (programs/frccr RecoveryOnlyRotates); committing to anything else would only burn an attempt.
    fn refusal(&self, req: &Request) -> Option<String> {
        (self.wallet.track == fr::TRACK_RECOVERY && !matches!(req.kind, fr::Kind::Rotate { .. }))
            .then(|| "the recovery key can only rotate the account's keys".into())
    }

    /// Run several requests in order, pipelined: each reveal carries the next request's commitment for the following
    /// cell, so in steady state an action is one transaction. This is the default way to run more than one request;
    /// `run` with `next: None` is for a single one. A request that fails does not stop the rest: the next one re-reads
    /// the chain, and a commitment already placed for it is simply used (or dies unconsumed, refunding its deposit).
    pub fn run_queue(&mut self, reqs: &[Request], timeout: Duration) -> Vec<Outcome> {
        let mut out = Vec::with_capacity(reqs.len());
        for (k, req) in reqs.iter().enumerate() {
            // the wallet declines to pipeline after a rotation or a solo action (`Wallet::next_commit`)
            out.push(self.run(req, reqs.get(k + 1), timeout));
        }
        out
    }

    /// Repeat `step` until the request is final or `timeout` passes. A step re-reads everything from the chain and a
    /// request executes at most once, so after a transient error the safe course is to step again.
    pub fn run(&mut self, req: &Request, next: Option<&Request>, timeout: Duration) -> Outcome {
        let t0 = Instant::now();
        let mut log: Vec<Step> = Vec::new();
        let mut errors: Vec<String> = Vec::new();
        self.seen = None;
        if let Some(why) = self.refusal(req) { return Outcome { done: false, log, errors: vec![why], refused: None }; }
        // An account from before the current layout cannot act until it is grown; do it first, once, for the holder.
        if let Err(e) = self.migrate() { errors.push(format!("could not update the account's layout: {e}")); }
        // the reimbursement is fixed here, once, so every attempt of this request commits the same action
        let owned;
        let req = if self.opt.reimburse {
            match self.with_reimbursement(req) {
                Ok(r) => { owned = r; &owned }
                Err(e) => return Outcome { done: false, log, errors: vec![e], refused: None },
            }
        } else { req };
        trace(t0, "migrated", "");
        while t0.elapsed() < timeout {
            let s = match self.step(req, next) {
                Ok(s) => s,
                Err(e) => { trace(t0, "step error", &e); errors.push(e); std::thread::sleep(self.opt.poll.max(Duration::from_secs(2))); continue; }
            };
            trace(t0, "step", &format!("{s:?}"));
            // a refusal no retry can change ends the request now, with the program's reason
            if let Step::RevealFailed(e) = &s {
                if let Some(why) = final_refusal(e) { log.push(s); errors.push(why.into()); return Outcome { done: false, log, errors, refused: Some(why) }; }
            }
            let done = s == Step::Done;
            if log.last() != Some(&s) {
                if let Some(f) = &self.on_step { f(&s); }
                log.push(s);
            }
            if done { return Outcome { done: true, log, errors, refused: None }; }
            std::thread::sleep(self.opt.poll);
        }
        Outcome { done: false, log, errors, refused: None }
    }
}

/// With FRCCR_TRACE set, each step of a request and its time since the start go to stderr, any provider key cut off.
fn trace(t0: Instant, what: &str, detail: &str) {
    if std::env::var_os("FRCCR_TRACE").is_none() { return; }
    let d = match detail.find("api-key=") { Some(k) => format!("{}api-key=***", detail.get(..k).unwrap_or("")), None => detail.to_string() };
    let _ = std::io::Write::write_fmt(&mut std::io::stderr(), format_args!("frccr {:>7.2}s {what} {d}\n", t0.elapsed().as_secs_f64()));
}

/// The guard in the holder's terms (docs/GUARD.md). Amounts are lamports, times are slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardInfo {
    pub slot: u64,
    /// A spending limit is in force.
    pub active: bool,
    /// A recovery or duress veto locked the account until the recovery key sets new keys.
    pub locked: bool,
    pub cap: u64,
    pub window: u64,
    pub hold: u64,
    /// Spent in the current window.
    pub spent: u64,
    /// Something is held: the slot it may execute from.
    pub held_mature: Option<u64>,
    /// The deposit floor and the allowed recipients (empty: any), kept as they are when the limit changes.
    pub d0: u64,
    pub allow: Vec<[u8; 32]>,
    /// The guardians' chain tips (None: not named), kept as they are when the other guardian changes.
    pub guardians: [Option<fr::Digest>; 2],
    pub guardian_deposit: u64,
    /// The heir: their address, chain tip, the wait after a claim, and the slot a pending claim pays at.
    pub heir: Option<([u8; 32], fr::Digest, u64, Option<u64>)>,
    pub duress: Option<fr::Digest>,
}

#[derive(Debug)]
pub struct Outcome {
    pub done: bool,
    pub log: Vec<Step>,
    /// Everything that went wrong on the way, as the network or program said it (may carry provider URLs).
    pub errors: Vec<String>,
    /// Set when the program refused for good, in words fit for the holder; retrying the same request cannot help.
    pub refused: Option<&'static str>,
}

/// The program's refusals that no retry of the same request can change, in the holder's words. Others (a closed
/// window, a full window, finality not yet provable) pass with time, and the engine tries again.
fn final_refusal(err: &str) -> Option<&'static str> {
    let code: u32 = err.split("\"Custom\":").nth(1)?.chars().take_while(char::is_ascii_digit).collect::<String>().parse().ok()?;
    Some(match code {
        6001 => "the account is frozen",
        6011 => "the action is malformed",
        6013 => "the recovery track may only rotate keys",
        6014 => "the accounts do not match the committed action",
        6015 => "the account cannot pay that and stay rent-exempt",
        6016 => "an action may not call the FR-CCR program",
        6024 => "this action must be alone in its transaction",
        _ => return None,
    })
}

/// The slot Afterglow's checkpoint proves, from every finalized provider's answer read with the vault: all must have
/// returned the account with identical bytes and Afterglow as owner, and it must parse for this genesis. Else None.
fn checkpoint<'a>(answers: impl Iterator<Item = Option<&'a Account>>, genesis: Option<&[u8; 32]>) -> Option<u64> {
    let g = genesis?;
    let mut first: Option<&Account> = None;
    for a in answers {
        let a = a?;
        match first { None => first = Some(a), Some(f) if f.data != a.data || f.owner != a.owner => return None, _ => {} }
    }
    let a = first?;
    frccr_core::afterglow::latest_slot(&frccr_core::afterglow::LATEST, &sol::pubkey(&a.owner).ok()?, &a.data, g)
}

/// Rule D's agreement: the finalized view exists only if every provider returned the account, with identical bytes.
/// The slot is the lowest any provider answered at, so "closed by slot f" holds for every provider.
fn agree(answers: Vec<Option<Account>>) -> View {
    let mut it = answers.into_iter();
    let first = it.next()??;
    let mut f = first.slot;
    for a in it {
        let a = a?;
        if a.data != first.data { return None; }
        f = f.min(a.slot);
    }
    Some((first.data, f))
}

/// Whether the account bytes `data` are on these two keys: each track holds the root its key gives for the
/// account's epoch and that track's cell. A label is public before its account exists, and nothing on chain ties it
/// to the roots first registered under it, so whoever registers it first chooses the keys: an account is not used,
/// funded or enrolled to until this holds (docs/GUARD.md section 11).
pub fn on_our_keys(main: &mut Wallet, rec: &mut Wallet, data: &[u8]) -> Result<bool, String> {
    let v = decode_vault(data).ok_or("the account does not decode")?;
    Ok(main.root(v.epoch, v.main.i).map_err(|e| e.to_string())? == v.main.root
        && rec.root(v.epoch, v.rec.i).map_err(|e| e.to_string())? == v.rec.root)
}

/// The refusal for an account someone else registered first.
pub const TAKEN: &str = "the account address was registered with someone else's keys first: do not use or fund it, and make new keys";

/// Register a new account: its main and recovery roots for cell 0, then `funding` lamports into it. Returns the
/// vault's address. The recovery wallet is the recovery key's view of the same label. An account already at the
/// address is accepted only if it is on these keys (`on_our_keys`): a run that registered it before, not a squatter.
pub fn enroll(main: &mut Wallet, rec: &mut Wallet, payer: &SigningKey, rpc: &Rpc, funding: u64) -> Result<Pubkey, String> {
    let program = main.program;
    let vault = ix::vault_address(&program, &main.label)?;
    if let Some(a) = rpc.account(&b58(&vault), "confirmed")? {
        return if on_our_keys(main, rec, &a.data)? { Ok(vault) } else { Err(TAKEN.into()) };
    }
    let p = main.params;
    let (mr, rr) = (main.root(0, 0).map_err(|e| e.to_string())?, rec.root(0, 0).map_err(|e| e.to_string())?);
    let me = payer.verifying_key().to_bytes();
    let ixs = vec![ix::register(&program, &vault, &me, &main.label, &p, &mr, &rr), ix::transfer(&me, &vault, funding)];
    let (tx, sig) = sol::transaction(&[payer], &ixs, &rpc.blockhash()?)?;
    rpc.send(&tx)?;
    let sig = b58(&sig);
    let deadline = Instant::now() + Duration::from_secs(45);
    while Instant::now() < deadline {
        match rpc.status(&sig)? {
            Some(Ok(())) => return Ok(vault),
            Some(Err(e)) => {
                // a register that lost a race to one with other keys: say so, rather than "try again"
                if let Some(a) = rpc.account(&b58(&vault), "confirmed")? {
                    if !on_our_keys(main, rec, &a.data)? { return Err(TAKEN.into()); }
                }
                return Err(format!("register failed on chain: {e}"));
            }
            None => std::thread::sleep(Duration::from_millis(250)),
        }
    }
    Err("register not confirmed within 45 s".into())
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_checkpoint_counts_only_when_every_provider_returns_the_same_afterglow_account() {
        use frccr_core::afterglow as ag;
        let g = [3u8; 32];
        let acct = |slot: u64, owner: &[u8; 32]| Account { data: ag::encode_latest(slot, &g, &[9; 32]).to_vec(), lamports: 1, slot: 500, owner: b58(owner) };
        let (a, b) = (acct(400, &ag::PROGRAM), acct(400, &ag::PROGRAM));
        assert_eq!(checkpoint([Some(&a), Some(&b)].into_iter(), Some(&g)), Some(400));
        assert_eq!(checkpoint([Some(&a), Some(&b)].into_iter(), None), None, "no agreed genesis");
        assert_eq!(checkpoint([Some(&a), None].into_iter(), Some(&g)), None, "a provider without it");
        let c = acct(464, &ag::PROGRAM);
        assert_eq!(checkpoint([Some(&a), Some(&c)].into_iter(), Some(&g)), None, "providers disagree");
        let d = acct(400, &[1; 32]);
        assert_eq!(checkpoint([Some(&d)].into_iter(), Some(&g)), None, "not owned by Afterglow");
    }

    use super::*;
    fn acc(d: &[u8], slot: u64) -> Option<Account> { Some(Account { data: d.to_vec(), lamports: 0, slot, owner: String::new() }) }

    #[test]
    fn an_account_keeps_the_parameters_it_was_registered_with() {
        use frccr_wallet::{encode_vault, Track, Vault};
        let flat = fr::Params { cluster: [7; 32], a_log2: 16, m: 8, dcom: 4, drev: 150, d0: 1_000_000, g: 256, cap: 10 };
        let banded = fr::Params { a_log2: fr::SHAPE_BANDED | 16, ..flat };
        let other_cluster = fr::Params { cluster: [8; 32], ..flat };
        let vault = |p: fr::Params| encode_vault(&Vault { label: [1; 32], params: p, epoch: 0, mode: 0, main: Track { i: 0, j: 0, root: [0; 48] },
            rec: Track { i: 0, j: 0, root: [0; 48] }, open_at: u64::MAX, c: vec![], recent: vec![] });
        let (old, new_one, foreign) = (vault(flat), vault(banded), vault(other_cluster));
        // a new default meets an older flat account: switch only once the finalized view agrees
        assert_eq!(registered_params(&banded, &old, Some(&old)), Ok(Some(flat)));
        assert!(registered_params(&banded, &old, None).is_err(), "nothing final yet: wait, commit nothing");
        assert!(registered_params(&banded, &old, Some(&new_one)).is_err(), "latest and finalized disagree: wait");
        // already matching, or not decodable yet: keep what we have
        assert_eq!(registered_params(&banded, &new_one, Some(&new_one)), Ok(None));
        assert_eq!(registered_params(&banded, &[0u8; 3], None), Ok(None));
        // never adopt parameters registered under another cluster tag
        assert!(registered_params(&flat, &foreign, Some(&foreign)).is_err());
    }

    #[test]
    fn only_refusals_that_cannot_change_end_a_request() {
        let e = |c: u32| format!("{{\"InstructionError\":[2,{{\"Custom\":{c}}}]}}");
        assert_eq!(final_refusal(&e(6013)), Some("the recovery track may only rotate keys"));
        assert_eq!(final_refusal(&e(6015)), Some("the account cannot pay that and stay rent-exempt"));
        for passing in [6003, 6004, 6006, 6007, 6018, 60130] { assert_eq!(final_refusal(&e(passing)), None, "{passing}"); }
        assert_eq!(final_refusal("connection reset"), None);
    }

    #[test]
    fn rule_d_needs_every_provider_and_identical_bytes() {
        assert_eq!(agree(vec![acc(b"x", 9), acc(b"x", 7)]), Some((b"x".to_vec(), 7)));
        assert_eq!(agree(vec![acc(b"x", 9), acc(b"y", 9)]), None, "one provider disagrees");
        assert_eq!(agree(vec![acc(b"x", 9), None]), None, "one provider has no account");
        assert_eq!(agree(vec![None, acc(b"x", 9)]), None);
        assert_eq!(agree(vec![]), None, "no provider, no view");
    }
}

#[cfg(test)]
mod seed_tests {
    use frccr_core as fr;

    /// The wallet's Falcon seed must be the one frccr-falcon has always derived, or keys granted before the native
    /// engine would not be found again.
    #[test]
    fn the_wallet_derives_falcon_seeds_as_frccr_falcon_does() {
        let key: fr::Key = [0x11; 64];
        let label = fr::label(&key);
        let p = fr::Params { cluster: [2; 32], a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1, g: 1, cap: 3 };
        let w = frccr_wallet::Wallet::new(key, label, fr::TRACK_MAIN, p, [3; 32]);
        for (epoch, n) in [(0, 0), (3, 17), (u32::MAX, u32::MAX)] {
            assert_eq!(w.session_seed(frccr_wallet::SCHEME_FALCON512, epoch, n), frccr_falcon::seed(&key, &label, epoch, n));
            assert_ne!(w.session_seed(frccr_wallet::SCHEME_ED25519, epoch, n), frccr_falcon::seed(&key, &label, epoch, n),
                       "the two schemes never share a seed");
        }
    }
}
