//! The guard: hold and veto, and the protections built on it (docs/GUARD.md).
//!
//! The guard is a fixed region at the end of the vault. Both programs keep it as plain bytes and call only these
//! functions on it, so the two builds cannot drift apart. A region of zeros is "no policy, nothing configured": an
//! account grown by `migrate` behaves exactly as before.
//!
//! Nothing here reads the clock or the accounts; the programs pass the slot and the account bytes in, which keeps every
//! function a pure step of the state machine proved in `proofs/easycrypt/HoldVeto.ec`.

use crate::{h, Digest, Expect, Kind, EXPECT_LAMPORTS, N};

/// Device branches: tracks `TRACK_DEVICE0 ..= TRACK_DEVICE0 + DEVICES - 1`.
pub const DEVICES: usize = 4;
pub const TRACK_DEVICE0: u8 = 2;
/// A Winternitz session holds 2^WOTS_HEIGHT one-time keys.
pub const WOTS_HEIGHT: u32 = 10;
/// The length of guardian, duress and heir hash chains: this many vetoes or claims before a chain must be renewed.
pub const CHAIN_LEN: u32 = 1024;
/// The longest window or hold a policy may set: about 28 days of 400 ms slots.
pub const MAX_SLOTS: u64 = 6_048_000;

pub const TAG_CHAIN: &[u8] = b"frccr.v3.chain\0";
pub const TAG_HELD: &[u8] = b"frccr.v3.held\0";

// ---------------------------------------------------------------- layout
pub const O_VER: usize = 0; // 1: a policy is in force
pub const O_LOCK: usize = 1; // 1: locked by a recovery or duress veto until the recovery track rotates
pub const O_OPEN_TRACK: usize = 2; // the track whose attempt the open window belongs to
pub const O_CAP: usize = 4;
pub const O_WINDOW: usize = 12;
pub const O_HOLD: usize = 20;
pub const O_WIN_START: usize = 28;
pub const O_WIN_SPENT: usize = 36;
pub const O_D0: usize = 44;
pub const O_ALLOW: usize = 52; // MAX_ALLOW x 32, unused entries zero
pub const O_HELD: usize = 180; // digest 48
pub const O_HELD_MATURE: usize = 228; // u64, 0: nothing held
pub const O_HELD_EPOCH: usize = 236; // u32
pub const O_GUARDIANS: usize = 240; // 2 x (tip 48, uses u32)
pub const O_GUARD_DEPOSIT: usize = 344;
pub const O_DURESS: usize = 352; // tip 48, uses u32
pub const O_HEIR_TO: usize = 404;
pub const O_HEIR: usize = 436; // tip 48, uses u32
pub const O_HEIR_WAIT: usize = 488;
pub const O_HEIR_AT: usize = 496; // u64, 0: no claim
pub const O_DEVICES: usize = 504; // DEVICES x (active u8, i u64, j u32, root 48)
pub const DEVICE_LEN: usize = 61;
pub const O_WOTS_BASE: usize = O_DEVICES + DEVICES * DEVICE_LEN; // 748: the session counter at the Winternitz grant
pub const O_WOTS_TRACK: usize = O_WOTS_BASE + 8; // the cell whose action made the grant: track u8, cell u64
pub const O_WOTS_CELL: usize = O_WOTS_TRACK + 1;
pub const LEN: usize = O_WOTS_CELL + 8; // 765

const CHAIN_REC: usize = N + 4;

#[inline] fn u32_at(d: &[u8], o: usize) -> u32 { u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) }
#[inline] fn u64_at(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
#[inline] fn put_u32(d: &mut [u8], o: usize, x: u32) { d[o..o + 4].copy_from_slice(&x.to_le_bytes()) }
#[inline] fn put_u64(d: &mut [u8], o: usize, x: u64) { d[o..o + 8].copy_from_slice(&x.to_le_bytes()) }
fn digest_at(d: &[u8], o: usize) -> Digest { d[o..o + N].try_into().unwrap() }

/// Errors, mapped to error codes by each program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardError {
    /// An action is already held: the next outside-policy action waits for it to execute or be vetoed.
    HoldBusy,
    /// Nothing is held, or the bytes given are not the held action.
    NotHeld,
    /// The held action has not matured.
    NotMature,
    /// The account is locked until the recovery track rotates.
    Locked,
    /// The credential does not open the chain, or the chain is not set or used up.
    BadChain,
    /// No such device, or it is not active.
    NoDevice,
    /// No heir, no claim, or the claim is not due.
    NoHeir,
    HeirNotDue,
    ClaimPending,
}

/// A read-only view of the guard bytes.
#[derive(Clone, Copy)]
pub struct View<'a>(pub &'a [u8]);

impl View<'_> {
    pub fn active(&self) -> bool { self.0[O_VER] == 1 }
    pub fn locked(&self) -> bool { self.0[O_LOCK] == 1 }
    pub fn open_track(&self) -> u8 { self.0[O_OPEN_TRACK] }
    pub fn cap(&self) -> u64 { u64_at(self.0, O_CAP) }
    pub fn window(&self) -> u64 { u64_at(self.0, O_WINDOW) }
    pub fn hold(&self) -> u64 { u64_at(self.0, O_HOLD) }
    pub fn win_start(&self) -> u64 { u64_at(self.0, O_WIN_START) }
    pub fn win_spent(&self) -> u64 { u64_at(self.0, O_WIN_SPENT) }
    /// The deposit floor: when set, it replaces the parameters' d0 in every deposit.
    pub fn d0(&self) -> u64 { u64_at(self.0, O_D0) }
    pub fn allow(&self) -> impl Iterator<Item = [u8; 32]> + '_ {
        (0..crate::MAX_ALLOW).map(|k| self.0[O_ALLOW + 32 * k..O_ALLOW + 32 * (k + 1)].try_into().unwrap()).filter(|a| *a != [0u8; 32])
    }
    pub fn held(&self) -> Option<(Digest, u64, u32)> {
        let m = u64_at(self.0, O_HELD_MATURE);
        (m != 0).then(|| (digest_at(self.0, O_HELD), m, u32_at(self.0, O_HELD_EPOCH)))
    }
    pub fn guardian(&self, k: usize) -> Option<(Digest, u32)> { chain_at(self.0, O_GUARDIANS + CHAIN_REC * k) }
    pub fn guard_deposit(&self) -> u64 { u64_at(self.0, O_GUARD_DEPOSIT) }
    pub fn duress(&self) -> Option<(Digest, u32)> { chain_at(self.0, O_DURESS) }
    pub fn heir(&self) -> Option<([u8; 32], Digest, u32, u64, u64)> {
        chain_at(self.0, O_HEIR).map(|(tip, uses)| (self.0[O_HEIR_TO..O_HEIR_TO + 32].try_into().unwrap(), tip, uses,
                                                    u64_at(self.0, O_HEIR_WAIT), u64_at(self.0, O_HEIR_AT)))
    }
    /// Device `d`'s track: (i, j, root), if active.
    pub fn device(&self, d: usize) -> Option<(u64, u32, Digest)> {
        let o = O_DEVICES + DEVICE_LEN * d;
        (d < DEVICES && self.0[o] == 1).then(|| (u64_at(self.0, o + 1), u32_at(self.0, o + 9), digest_at(self.0, o + 13)))
    }
    pub fn wots_base(&self) -> u64 { u64_at(self.0, O_WOTS_BASE) }
    /// The cell (track, index) whose action granted the Winternitz session: with the epoch it names the session's keys.
    pub fn wots_cell(&self) -> (u8, u64) { (self.0[O_WOTS_TRACK], u64_at(self.0, O_WOTS_CELL)) }
}

fn chain_at(d: &[u8], o: usize) -> Option<(Digest, u32)> {
    let tip = digest_at(d, o);
    (tip != [0u8; N]).then(|| (tip, u32_at(d, o + N)))
}

/// Is `t` a device branch track, and which device.
pub fn device_of(t: u8) -> Option<usize> {
    let d = t.checked_sub(TRACK_DEVICE0)? as usize;
    (d < DEVICES).then_some(d)
}

// ---------------------------------------------------------------- hash chains

/// The chain's next value down: tip = chain_step(x) for the credential x revealed next.
pub fn chain_step(x: &Digest) -> Digest { h(TAG_CHAIN, &[x]) }

/// The credential a holder of `seed` reveals after `used` earlier reveals: H^(CHAIN_LEN - 1 - used)(seed). Stateless: the
/// chain's use count is on chain. None once the chain is used up.
pub fn chain_credential(seed: &Digest, used: u32) -> Option<Digest> {
    let steps = CHAIN_LEN.checked_sub(used)?.checked_sub(1)?;
    let mut x = *seed;
    for _ in 0..steps { x = chain_step(&x); }
    Some(x)
}

/// The tip to store for a chain made from `seed`: H^CHAIN_LEN(seed).
pub fn chain_tip(seed: &Digest) -> Digest { let mut x = *seed; for _ in 0..CHAIN_LEN { x = chain_step(&x); } x }

/// Accept one credential on the chain record at `o`: H(x) must equal the tip, which then becomes x.
fn chain_open(d: &mut [u8], o: usize, x: &Digest) -> Result<(), GuardError> {
    let tip = digest_at(d, o);
    if tip == [0u8; N] || chain_step(x) != tip || u32_at(d, o + N) >= CHAIN_LEN { return Err(GuardError::BadChain); }
    d[o..o + N].copy_from_slice(x);
    let used = u32_at(d, o + N) + 1;
    put_u32(d, o + N, used);
    Ok(())
}

// ---------------------------------------------------------------- the policy

/// What the program does with a revealed action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Execute now; `out` lamports count against the window.
    Execute { out: u64 },
    /// Record it and execute it only after the hold, unless vetoed.
    Hold,
}

/// The digest under which a held action is recorded.
pub fn held_digest(action_bytes: &[u8]) -> Digest { h(TAG_HELD, &[action_bytes]) }

/// The worst case the account's own lamports may fall by under a bound, if the bound limits them.
///
/// Only the first lamport expectation on the account is read, and only its `min`. That is safe because both programs
/// check every expectation after the call, `min` and `max` (`execute` in `programs/frccr` and `programs/frccr-fast`):
/// the real change `d` satisfies `d >= min_i` for every `i`, so the drop is at most `-max_i(min_i)`, which is never
/// more than `-min_first`. Counting the first can only over-count what leaves the account. `max` bounds a gain, so it
/// has no bearing on outflow. Test: `bound_out_never_undercounts`.
fn bound_out(expect: &[Expect], vault: &[u8; 32]) -> Option<u64> {
    expect.iter().find(|e| e.account == *vault && e.what == EXPECT_LAMPORTS).map(|e| e.min.min(0).unsigned_abs())
}

/// Is the new policy no looser than the one in force, in every field?
fn tightens(g: View, cap: u64, window: u64, hold: u64, d0: u64, allow: &[[u8; 32]], off: bool) -> bool {
    if !g.active() { return true; } // from no policy, any policy (or none) is at least as tight
    if off { return false; }
    let old: Vec<[u8; 32]> = g.allow().collect();
    let allow_ok = if old.is_empty() { true } else { !allow.is_empty() && allow.iter().all(|a| old.contains(a)) };
    cap <= g.cap() && window >= g.window() && hold >= g.hold() && d0 >= g.d0() && allow_ok
}

/// Walk an action: its outflow, and whether anything in it is never inside the policy.
fn walk(g: View, k: &Kind, vault: &[u8; 32], bound: Option<u64>, out: &mut u64, never: &mut bool) {
    let allowed = |to: &[u8; 32]| { let mut a = g.allow().peekable(); a.peek().is_none() || g.allow().any(|x| x == *to) };
    match k {
        Kind::Transfer { to, lamports } => { *out = out.saturating_add(*lamports); if !allowed(to) { *never = true; } }
        Kind::Tip { lamports } => *out = out.saturating_add(*lamports),
        // a call to another program runs with the account signing, so it can reach whatever the account is the
        // authority of (its tokens, a token account's owner or delegate, authorities it holds elsewhere), which no
        // lamport count values: under a policy it is always held. A bound still says what it may take, for the window
        // count when the held action executes (GUARD.md section 8)
        Kind::Invoke { .. } => { if let Some(b) = bound { *out = out.saturating_add(b); } *never = true }
        Kind::SessionGrant { cap, .. } | Kind::SessionGrantFalcon { cap, .. } | Kind::SessionGrantWots { cap, .. } => *out = out.saturating_add(*cap),
        Kind::SessionRevoke | Kind::Noop | Kind::RevokeDevice { .. } | Kind::Veto => {}
        Kind::SetPolicy { cap, window, hold, d0, allow, off } => if !tightens(g, *cap, *window, *hold, *d0, allow, *off) { *never = true },
        Kind::Rotate { .. } | Kind::SetGuardians { .. } | Kind::SetDuress { .. } | Kind::SetHeir { .. } | Kind::AddDevice { .. } => *never = true,
        Kind::Batch(items) => for it in items { walk(g, it, vault, bound, out, never) },
        Kind::Solo(inner) => walk(g, inner, vault, bound, out, never),
        // an Invoke counts once at the bound's worst case, however many the inner action holds
        Kind::Bound { expect, inner } => {
            let b = bound_out(expect, vault);
            let mut inner_out = 0u64;
            walk(g, inner, vault, b, &mut inner_out, never);
            *out = out.saturating_add(match b { Some(b) if contains_invoke(inner) => inner_out.max(b), _ => inner_out });
        }
    }
}

fn contains_invoke(k: &Kind) -> bool {
    match k {
        Kind::Invoke { .. } => true,
        Kind::Batch(items) => items.iter().any(contains_invoke),
        Kind::Solo(inner) | Kind::Bound { inner, .. } => contains_invoke(inner),
        _ => false,
    }
}

/// The window's spending as of `slot`: a window older than `L` slots has ended.
fn window_now(g: View, slot: u64) -> (u64, u64) {
    if g.win_start() == 0 || slot >= g.win_start().saturating_add(g.window()) { (slot.max(1), 0) } else { (g.win_start(), g.win_spent()) }
}

/// The lamports an action can take out of the account, as the policy counts them.
pub fn outflow(g: View, kind: &Kind, vault: &[u8; 32]) -> u64 {
    let (mut out, mut never) = (0u64, false);
    walk(g, kind, vault, None, &mut out, &mut never);
    out
}

/// Decide what a revealed action does. `recovery` is true on the recovery track, whose rotations already waited.
pub fn classify(g: View, kind: &Kind, recovery: bool, slot: u64, vault: &[u8; 32]) -> Verdict {
    if recovery { return Verdict::Execute { out: 0 }; }
    if !g.active() && !g.locked() { return Verdict::Execute { out: 0 }; }
    let (mut out, mut never) = (0u64, false);
    walk(g, kind, vault, None, &mut out, &mut never);
    if g.locked() { return if out > 0 || never { Verdict::Hold } else { Verdict::Execute { out: 0 } }; }
    if never { return Verdict::Hold; }
    let (_, spent) = window_now(g, slot);
    if spent.saturating_add(out) > g.cap() { Verdict::Hold } else { Verdict::Execute { out } }
}

/// Count `out` lamports against the window (an action that executes, held or not).
pub fn charge(d: &mut [u8], slot: u64, out: u64) {
    let (start, spent) = window_now(View(d), slot);
    put_u64(d, O_WIN_START, start);
    put_u64(d, O_WIN_SPENT, spent.saturating_add(out));
}

/// Record a held action, maturing `hold` slots from now.
pub fn hold(d: &mut [u8], action_bytes: &[u8], slot: u64, epoch: u32) -> Result<(), GuardError> {
    if View(d).held().is_some() { return Err(GuardError::HoldBusy); }
    d[O_HELD..O_HELD + N].copy_from_slice(&held_digest(action_bytes));
    put_u64(d, O_HELD_MATURE, slot.saturating_add(View(d).hold()).max(1));
    put_u32(d, O_HELD_EPOCH, epoch);
    Ok(())
}

/// Take the held action for execution: the bytes must be the held ones, matured, in this epoch, and not locked.
pub fn release(d: &mut [u8], action_bytes: &[u8], slot: u64, epoch: u32) -> Result<(), GuardError> {
    let v = View(d);
    let (digest, mature, e) = v.held().ok_or(GuardError::NotHeld)?;
    if v.locked() { return Err(GuardError::Locked); }
    if digest != held_digest(action_bytes) || e != epoch { return Err(GuardError::NotHeld); }
    if slot < mature { return Err(GuardError::NotMature); }
    clear_held(d);
    Ok(())
}

pub fn clear_held(d: &mut [u8]) { d[O_HELD..O_HELD_EPOCH + 4].fill(0); }

/// Apply an executed action's guard settings (policy, guardians, duress, heir, devices). Other kinds are untouched.
/// The decoder already refuses a device index at or above `DEVICES`, and `SetGuardians` carries exactly two tips by
/// type; the bounds are checked again here, at the write, so that no caller has to be trusted to have decoded first.
/// An error leaves the instruction to fail, which undoes anything a batch applied before it.
pub fn apply(d: &mut [u8], kind: &Kind) -> Result<(), GuardError> {
    if d.len() < LEN { return Err(GuardError::NoDevice); }
    match kind {
        Kind::SetPolicy { cap, window, hold, d0, allow, off } => {
            if *off { d[O_VER] = 0; return Ok(()); }
            d[O_VER] = 1;
            put_u64(d, O_CAP, *cap); put_u64(d, O_WINDOW, *window); put_u64(d, O_HOLD, *hold); put_u64(d, O_D0, *d0);
            d[O_ALLOW..O_HELD].fill(0);
            for (k, a) in allow.iter().take(crate::MAX_ALLOW).enumerate() { d[O_ALLOW + 32 * k..O_ALLOW + 32 * (k + 1)].copy_from_slice(a); }
        }
        Kind::SetGuardians { tips, deposit } => {
            const _: () = assert!(O_GUARDIANS + CHAIN_REC * 2 <= O_GUARD_DEPOSIT);
            for (k, t) in tips.iter().enumerate() {
                let o = O_GUARDIANS + CHAIN_REC * k;
                d[o..o + N].copy_from_slice(t); put_u32(d, o + N, 0);
            }
            put_u64(d, O_GUARD_DEPOSIT, *deposit);
        }
        Kind::SetDuress { tip } => { d[O_DURESS..O_DURESS + N].copy_from_slice(tip); put_u32(d, O_DURESS + N, 0); }
        Kind::Veto => { clear_held(d); put_u64(d, O_HEIR_AT, 0); }
        Kind::SetHeir { to, tip, wait } => {
            d[O_HEIR_TO..O_HEIR_TO + 32].copy_from_slice(to);
            d[O_HEIR..O_HEIR + N].copy_from_slice(tip); put_u32(d, O_HEIR + N, 0);
            put_u64(d, O_HEIR_WAIT, *wait); put_u64(d, O_HEIR_AT, 0);
        }
        Kind::AddDevice { d: k, root } => {
            if *k as usize >= DEVICES { return Err(GuardError::NoDevice); }
            let o = O_DEVICES + DEVICE_LEN * *k as usize;
            d[o] = 1; put_u64(d, o + 1, 0); put_u32(d, o + 9, 0); d[o + 13..o + 13 + N].copy_from_slice(root);
        }
        Kind::RevokeDevice { d: k } => { if *k as usize >= DEVICES { return Err(GuardError::NoDevice); } let o = O_DEVICES + DEVICE_LEN * *k as usize; d[o..o + DEVICE_LEN].fill(0); }
        Kind::Batch(items) => for it in items { apply(d, it)? },
        Kind::Solo(inner) | Kind::Bound { inner, .. } => apply(d, inner)?,
        _ => {}
    }
    Ok(())
}

/// A rotation starts a new epoch: device branches belong to the old one. A recovery-track rotation clears the whole
/// guard (policy, lock, guardians, duress, heir): whoever held the everyday key may have set any of it, and the owner
/// sets it again under the new keys.
pub fn on_rotate(d: &mut [u8], recovery: bool) {
    if recovery { d.fill(0); return; }
    d[O_DEVICES..O_DEVICES + DEVICES * DEVICE_LEN].fill(0);
    clear_held(d);
}

// ---------------------------------------------------------------- vetoes and claims

/// Who vetoes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vetoer { Everyday, Recovery, Guardian(usize), Duress }

/// Apply a veto whose credential the program has already checked (tracks) or checks here (chains). Returns the
/// deposit the submitter must pay into the account (a guardian's).
pub fn veto(d: &mut [u8], who: Vetoer, x: Option<&Digest>) -> Result<u64, GuardError> {
    let mut deposit = 0;
    match who {
        Vetoer::Everyday => {}
        Vetoer::Recovery => d[O_LOCK] = 1,
        Vetoer::Guardian(k) => {
            if k >= 2 { return Err(GuardError::BadChain); }
            chain_open(d, O_GUARDIANS + CHAIN_REC * k, x.ok_or(GuardError::BadChain)?)?;
            deposit = View(d).guard_deposit();
        }
        Vetoer::Duress => { chain_open(d, O_DURESS, x.ok_or(GuardError::BadChain)?)?; d[O_LOCK] = 1; }
    }
    clear_held(d);
    put_u64(d, O_HEIR_AT, 0);
    Ok(deposit)
}

/// The heir starts the wait.
pub fn heir_claim(d: &mut [u8], x: &Digest, slot: u64) -> Result<u64, GuardError> {
    let (_, _, _, wait, at) = View(d).heir().ok_or(GuardError::NoHeir)?;
    if at != 0 { return Err(GuardError::ClaimPending); }
    chain_open(d, O_HEIR, x)?;
    let at = slot.max(1);
    put_u64(d, O_HEIR_AT, at);
    Ok(at.saturating_add(wait))
}

/// Any action by the everyday key cancels a pending heir claim: the owner is alive. True if one was cancelled.
pub fn owner_acted(d: &mut [u8]) -> bool {
    let had = u64_at(d, O_HEIR_AT) != 0;
    put_u64(d, O_HEIR_AT, 0);
    had
}

/// The heir's address, once the wait is over.
pub fn heir_due(d: &[u8], slot: u64) -> Result<[u8; 32], GuardError> {
    let (to, _, _, wait, at) = View(d).heir().ok_or(GuardError::NoHeir)?;
    if at == 0 { return Err(GuardError::NoHeir); }
    if slot < at.saturating_add(wait) { return Err(GuardError::HeirNotDue); }
    Ok(to)
}

// ---------------------------------------------------------------- device branches

pub fn set_open_track(d: &mut [u8], t: u8) { d[O_OPEN_TRACK] = t; }

/// Move device `k` to (i, j, root). A device whose attempts run out is ended; it is not the account's main track.
pub fn set_device(d: &mut [u8], k: usize, i: u64, j: u32, root: &Digest) {
    let o = O_DEVICES + DEVICE_LEN * k;
    put_u64(d, o + 1, i); put_u32(d, o + 9, j); d[o + 13..o + 13 + N].copy_from_slice(root);
}
pub fn end_device(d: &mut [u8], k: usize) { let o = O_DEVICES + DEVICE_LEN * k; d[o..o + DEVICE_LEN].fill(0); }

/// Record a Winternitz grant: the counter it starts from and the cell that made it.
pub fn set_wots(d: &mut [u8], seq: u64, track: u8, cell: u64) {
    put_u64(d, O_WOTS_BASE, seq); d[O_WOTS_TRACK] = track; put_u64(d, O_WOTS_CELL, cell);
}

// ---------------------------------------------------------------- Winternitz quick pay

/// Winternitz parameters: base 16, 32-byte values, 64 message digits and 3 checksum digits.
pub const WOTS_W: u32 = 16;
pub const WOTS_LEN1: usize = 64;
pub const WOTS_LEN: usize = 67;
pub const WOTS_SIG_LEN: usize = WOTS_LEN * 32;

#[cfg(not(target_os = "solana"))]
const TAG_WOTS_SK: &[u8] = b"frccr.v3.wots-sk\0";
const TAG_WOTS_CHAIN: &[u8] = b"frccr.v3.wots-chain\0";
const TAG_WOTS_LEAF: &[u8] = b"frccr.v3.wots-leaf\0";
const TAG_WOTS_NODE: &[u8] = b"frccr.v3.wots-node\0";
const TAG_WOTS_MSG: &[u8] = b"frccr.v3.wots-msg\0";

/// Keccak-256 of the concatenated parts (one call; the Winternitz and check-word hashes use it).
pub fn keccak(parts: &[&[u8]]) -> [u8; 32] { solana_keccak_hasher::hashv(parts).to_bytes() }
fn k256(parts: &[&[u8]]) -> [u8; 32] { keccak(parts) }

/// The 32-byte message a Winternitz session key signs to move `lamports` to `to` at counter `seq`.
pub fn wots_msg(program: &[u8; 32], label: &[u8; 32], epoch: u32, seq: u64, to: &[u8; 32], lamports: u64) -> [u8; 32] {
    k256(&[TAG_WOTS_MSG, program, label, &epoch.to_le_bytes(), &seq.to_le_bytes(), to, &lamports.to_le_bytes()])
}

/// The 67 base-16 digits signed: the message's 64 nibbles, then the checksum's 3.
fn digits(m: &[u8; 32]) -> [u8; WOTS_LEN] {
    let mut out = [0u8; WOTS_LEN];
    for (k, b) in m.iter().enumerate() { out[2 * k] = b >> 4; out[2 * k + 1] = b & 15; }
    let csum: u32 = out[..WOTS_LEN1].iter().map(|&x| (WOTS_W - 1) - u32::from(x)).sum(); // at most 960: 3 digits
    out[64] = ((csum >> 8) & 15) as u8; out[65] = ((csum >> 4) & 15) as u8; out[66] = (csum & 15) as u8;
    out
}

/// One chain step, separated by account, epoch, leaf, chain and step, so a value is never useful at another position.
fn wots_step(label: &[u8; 32], epoch: u32, leaf: u32, chain: u8, step: u8, x: &[u8; 32]) -> [u8; 32] {
    k256(&[TAG_WOTS_CHAIN, label, &epoch.to_le_bytes(), &leaf.to_le_bytes(), &[chain, step], x])
}

fn wots_climb(label: &[u8; 32], epoch: u32, leaf: u32, chain: u8, from: u8, to: u8, mut x: [u8; 32]) -> [u8; 32] {
    for s in from..to { x = wots_step(label, epoch, leaf, chain, s, &x); }
    x
}

fn wots_leaf_hash(ends: &[[u8; 32]; WOTS_LEN]) -> [u8; 32] {
    let mut parts: [&[u8]; WOTS_LEN + 1] = [&[]; WOTS_LEN + 1];
    parts[0] = TAG_WOTS_LEAF;
    for (k, e) in ends.iter().enumerate() { parts[k + 1] = e; }
    k256(&parts)
}

/// Verify a payment: the signature `sig` (67 x 32 bytes) of message `m` under leaf `leaf`, and `path` (WOTS_HEIGHT x
/// 32 bytes) from that leaf to `root`. Hash-only; at most 67 x 15 chain steps.
pub fn wots_verify(root: &[u8; 32], label: &[u8; 32], epoch: u32, leaf: u32, m: &[u8; 32], sig: &[u8], path: &[u8]) -> bool {
    if sig.len() != WOTS_SIG_LEN || path.len() != 32 * WOTS_HEIGHT as usize || leaf >= (1 << WOTS_HEIGHT) { return false; }
    let dg = digits(m);
    let mut ends = [[0u8; 32]; WOTS_LEN];
    for k in 0..WOTS_LEN {
        let s: [u8; 32] = sig[32 * k..32 * (k + 1)].try_into().unwrap();
        ends[k] = wots_climb(label, epoch, leaf, k as u8, dg[k], (WOTS_W - 1) as u8, s);
    }
    let mut node = wots_leaf_hash(&ends);
    let mut idx = leaf;
    for lvl in 0..WOTS_HEIGHT as usize {
        let sib = &path[32 * lvl..32 * (lvl + 1)];
        node = if idx & 1 == 0 { k256(&[TAG_WOTS_NODE, &node, sib]) } else { k256(&[TAG_WOTS_NODE, sib, &node]) };
        idx >>= 1;
    }
    node == *root
}

/// Wallet side: the one-time keys of a session, derived from `seed` (`Wallet::session_seed`), so any device rebuilds them.
#[cfg(not(target_os = "solana"))]
pub mod wots {
    use super::*;

    const TAG_WOTS_SEED: &[u8] = b"frccr.v3.wots-seed\0";

    /// The seed of the session granted at cell (epoch, track, cell): one per grant, so two grants never share a
    /// one-time key, and found again from the chain (`View::wots_cell`) by any device holding `key`.
    /// The label is bound in: one key behind two accounts must never give both the same one-time secrets.
    pub fn seed(key: &[u8], label: &[u8; 32], epoch: u32, track: u8, cell: u64) -> [u8; 32] {
        k256(&[TAG_WOTS_SEED, key, label, &epoch.to_le_bytes(), &[track], &cell.to_le_bytes()])
    }

    fn sk(seed: &[u8], leaf: u32, chain: u8) -> [u8; 32] { k256(&[TAG_WOTS_SK, seed, &leaf.to_le_bytes(), &[chain]]) }

    /// The leaf's public-key hash.
    pub fn leaf(seed: &[u8], label: &[u8; 32], epoch: u32, leaf: u32) -> [u8; 32] {
        let mut ends = [[0u8; 32]; WOTS_LEN];
        for (k, e) in ends.iter_mut().enumerate() { *e = wots_climb(label, epoch, leaf, k as u8, 0, (WOTS_W - 1) as u8, sk(seed, leaf, k as u8)); }
        wots_leaf_hash(&ends)
    }

    /// Every level of the tree, leaves first (2^WOTS_HEIGHT leaves). About 690,000 Keccak calls; cache it.
    pub fn tree(seed: &[u8], label: &[u8; 32], epoch: u32) -> Vec<Vec<[u8; 32]>> {
        tree_from_leaves((0..1u32 << WOTS_HEIGHT).map(|l| leaf(seed, label, epoch, l)).collect())
    }

    /// The tree over given leaf hashes (2^WOTS_HEIGHT of them).
    pub fn tree_from_leaves(leaves: Vec<[u8; 32]>) -> Vec<Vec<[u8; 32]>> {
        let mut levels = vec![leaves];
        while levels.last().map_or(0, Vec::len) > 1 {
            let prev = levels.last().unwrap();
            levels.push(prev.chunks_exact(2).map(|p| k256(&[TAG_WOTS_NODE, &p[0], &p[1]])).collect());
        }
        levels
    }

    pub fn root(tree: &[Vec<[u8; 32]>]) -> [u8; 32] { tree.last().and_then(|l| l.first()).copied().unwrap_or([0; 32]) }

    pub fn path(tree: &[Vec<[u8; 32]>], leaf: u32) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 * WOTS_HEIGHT as usize);
        let mut idx = leaf as usize;
        for lvl in &tree[..tree.len() - 1] { out.extend_from_slice(&lvl[idx ^ 1]); idx >>= 1; }
        out
    }

    /// Sign `m` with leaf `leaf`. A leaf must sign one message only; the vault's counter makes a second one useless.
    pub fn sign(seed: &[u8], label: &[u8; 32], epoch: u32, leaf: u32, m: &[u8; 32]) -> Vec<u8> {
        let dg = digits(m);
        let mut out = Vec::with_capacity(WOTS_SIG_LEN);
        for k in 0..WOTS_LEN { out.extend_from_slice(&wots_climb(label, epoch, leaf, k as u8, 0, dg[k], sk(seed, leaf, k as u8))); }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Kind;

    const VAULT: [u8; 32] = [7; 32];

    fn policy(cap: u64, window: u64, hold: u64) -> Vec<u8> {
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::SetPolicy { cap, window, hold, d0: 0, allow: vec![], off: false }).unwrap();
        d
    }

    #[test]
    fn no_policy_executes_everything() {
        let d = vec![0u8; LEN];
        for k in [Kind::Transfer { to: [1; 32], lamports: u64::MAX }, Kind::Rotate { main_root: [0; N], rec_root: [0; N] },
                  Kind::Invoke { program: [2; 32], metas: vec![], data: vec![] }] {
            assert_eq!(classify(View(&d), &k, false, 10, &VAULT), Verdict::Execute { out: 0 });
        }
    }

    #[test]
    fn cap_per_window() {
        let mut d = policy(100, 50, 20);
        let t = |l| Kind::Transfer { to: [1; 32], lamports: l };
        assert_eq!(classify(View(&d), &t(60), false, 10, &VAULT), Verdict::Execute { out: 60 });
        charge(&mut d, 10, 60);
        assert_eq!(classify(View(&d), &t(40), false, 20, &VAULT), Verdict::Execute { out: 40 });
        assert_eq!(classify(View(&d), &t(41), false, 20, &VAULT), Verdict::Hold);
        // the window has ended by slot 60
        assert_eq!(classify(View(&d), &t(100), false, 60, &VAULT), Verdict::Execute { out: 100 });
    }

    #[test]
    fn loosening_is_held_tightening_is_not() {
        let d = policy(100, 50, 20);
        let set = |cap, hold| Kind::SetPolicy { cap, window: 50, hold, d0: 0, allow: vec![], off: false };
        assert_eq!(classify(View(&d), &set(50, 40), false, 1, &VAULT), Verdict::Execute { out: 0 });
        assert_eq!(classify(View(&d), &set(200, 20), false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&d), &set(100, 10), false, 1, &VAULT), Verdict::Hold);
        let off = Kind::SetPolicy { cap: 0, window: 0, hold: 0, d0: 0, allow: vec![], off: true };
        assert_eq!(classify(View(&d), &off, false, 1, &VAULT), Verdict::Hold);
        for k in [Kind::Rotate { main_root: [0; N], rec_root: [0; N] }, Kind::AddDevice { d: 0, root: [1; N] },
                  Kind::SetHeir { to: [1; 32], tip: [1; N], wait: 9 }, Kind::SetDuress { tip: [1; N] }] {
            assert_eq!(classify(View(&d), &k, false, 1, &VAULT), Verdict::Hold);
        }
        assert_eq!(classify(View(&d), &Kind::RevokeDevice { d: 1 }, false, 1, &VAULT), Verdict::Execute { out: 0 });
        // the recovery track's rotation already waited
        assert_eq!(classify(View(&d), &Kind::Rotate { main_root: [0; N], rec_root: [0; N] }, true, 1, &VAULT), Verdict::Execute { out: 0 });
    }

    #[test]
    fn allow_list_and_sessions_count() {
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::SetPolicy { cap: 1000, window: 50, hold: 20, d0: 0, allow: vec![[1; 32]], off: false }).unwrap();
        assert_eq!(classify(View(&d), &Kind::Transfer { to: [1; 32], lamports: 5 }, false, 1, &VAULT), Verdict::Execute { out: 5 });
        assert_eq!(classify(View(&d), &Kind::Transfer { to: [2; 32], lamports: 5 }, false, 1, &VAULT), Verdict::Hold);
        let grant = Kind::SessionGrantWots { root: [3; 32], expires_slot: 9, cap: 2000 };
        assert_eq!(classify(View(&d), &grant, false, 1, &VAULT), Verdict::Hold);
    }

    /// Under a policy a call to another program is always held, bound or not, and wherever it sits in a batch;
    /// when the held action executes, its window charge is still the bound's worst case.
    #[test]
    fn invoke_is_always_held_under_a_policy() {
        let d = policy(100, 50, 20);
        let inv = Kind::Invoke { program: [2; 32], metas: vec![], data: vec![] };
        let bound = |min: i64| Kind::Bound { expect: vec![Expect { account: VAULT, what: EXPECT_LAMPORTS, min, max: 0 }], inner: Box::new(inv.clone()) };
        for k in [inv.clone(), bound(0), bound(-80), bound(-120),
                  Kind::Batch(vec![Kind::Transfer { to: [1; 32], lamports: 1 }, inv.clone()]),
                  Kind::Solo(Box::new(bound(-1)))] {
            assert_eq!(classify(View(&d), &k, false, 1, &VAULT), Verdict::Hold, "{k:?}");
        }
        assert_eq!(outflow(View(&d), &bound(-80), &VAULT), 80);
        // while locked, too, and with no policy an account still runs whatever its key signs
        let mut locked = policy(100, 50, 20);
        locked[O_LOCK] = 1;
        assert_eq!(classify(View(&locked), &bound(0), false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&vec![0u8; LEN]), &bound(-80), false, 1, &VAULT), Verdict::Execute { out: 0 });
    }

    #[test]
    fn hold_release_and_veto() {
        let mut d = policy(100, 50, 20);
        let a = b"the action bytes".to_vec();
        hold(&mut d, &a, 100, 3).unwrap();
        assert_eq!(hold(&mut d, b"another", 101, 3), Err(GuardError::HoldBusy));
        assert_eq!(release(&mut d, &a, 119, 3), Err(GuardError::NotMature));
        assert_eq!(release(&mut d, b"other bytes", 120, 3), Err(GuardError::NotHeld));
        assert_eq!(release(&mut d, &a, 120, 4), Err(GuardError::NotHeld));
        let mut v = d.clone();
        veto(&mut v, Vetoer::Everyday, None).unwrap();
        assert_eq!(release(&mut v, &a, 200, 3), Err(GuardError::NotHeld));
        release(&mut d, &a, 120, 3).unwrap();
        assert!(View(&d).held().is_none());
    }

    #[test]
    fn recovery_veto_locks_until_recovery_rotates() {
        let mut d = policy(100, 50, 20);
        veto(&mut d, Vetoer::Recovery, None).unwrap();
        assert!(View(&d).locked());
        assert_eq!(classify(View(&d), &Kind::Transfer { to: [1; 32], lamports: 1 }, false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&d), &Kind::Noop, false, 1, &VAULT), Verdict::Execute { out: 0 });
        hold(&mut d, b"x", 1, 0).unwrap();
        assert_eq!(release(&mut d, b"x", 1000, 0), Err(GuardError::Locked));
        on_rotate(&mut d, false);
        assert!(View(&d).locked());
        on_rotate(&mut d, true);
        assert!(!View(&d).locked() && !View(&d).active());
    }

    #[test]
    fn chains_open_once_each_step() {
        let seed = [5u8; N];
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::SetGuardians { tips: [chain_tip(&seed), [0; N]], deposit: 77 }).unwrap();
        let x0 = chain_credential(&seed, 0).unwrap();
        assert_eq!(veto(&mut d, Vetoer::Guardian(0), Some(&x0)), Ok(77));
        // the same credential again fails: the tip moved down the chain
        assert_eq!(veto(&mut d, Vetoer::Guardian(0), Some(&x0)), Err(GuardError::BadChain));
        let x1 = chain_credential(&seed, 1).unwrap();
        assert_eq!(veto(&mut d, Vetoer::Guardian(0), Some(&x1)), Ok(77));
        assert_eq!(veto(&mut d, Vetoer::Guardian(1), Some(&x1)), Err(GuardError::BadChain));
        // duress locks
        apply(&mut d, &Kind::SetDuress { tip: chain_tip(&[6; N]) }).unwrap();
        veto(&mut d, Vetoer::Duress, Some(&chain_credential(&[6; N], 0).unwrap())).unwrap();
        assert!(View(&d).locked());
    }

    #[test]
    fn heir_claim_wait_and_cancel() {
        let seed = [8u8; N];
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::SetHeir { to: [4; 32], tip: chain_tip(&seed), wait: 100 }).unwrap();
        assert_eq!(heir_due(&d, 1000), Err(GuardError::NoHeir));
        assert_eq!(heir_claim(&mut d, &chain_credential(&seed, 0).unwrap(), 10), Ok(110));
        assert_eq!(heir_due(&d, 109), Err(GuardError::HeirNotDue));
        assert!(owner_acted(&mut d));
        assert_eq!(heir_due(&d, 1000), Err(GuardError::NoHeir));
        heir_claim(&mut d, &chain_credential(&seed, 1).unwrap(), 200).unwrap();
        assert_eq!(heir_due(&d, 300), Ok([4; 32]));
    }

    #[test]
    fn devices_add_revoke_and_end_with_the_epoch() {
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::AddDevice { d: 2, root: [9; N] }).unwrap();
        assert_eq!(View(&d).device(2), Some((0, 0, [9; N])));
        assert_eq!(device_of(4), Some(2));
        apply(&mut d, &Kind::RevokeDevice { d: 2 }).unwrap();
        assert_eq!(View(&d).device(2), None);
        apply(&mut d, &Kind::AddDevice { d: 1, root: [9; N] }).unwrap();
        on_rotate(&mut d, false);
        assert_eq!(View(&d).device(1), None);
    }

    #[test]
    fn wots_seeds_differ_per_account_and_cell() {
        let k = [9u8; 48];
        let base = wots::seed(&k, &[1; 32], 0, 0, 5);
        assert_ne!(base, wots::seed(&k, &[2; 32], 0, 0, 5), "another account from the same key");
        assert_ne!(base, wots::seed(&k, &[1; 32], 1, 0, 5), "another epoch");
        assert_ne!(base, wots::seed(&k, &[1; 32], 0, 2, 5), "another track");
        assert_ne!(base, wots::seed(&k, &[1; 32], 0, 0, 6), "another cell");
    }

    #[test]
    fn wots_sign_verify() {
        let seed = b"a session seed".to_vec();
        let label = [3u8; 32];
        // the tested leaves are real; the rest are stand-ins, which the path check cannot tell apart (the full tree is
        // built by `wots_full_tree`, ignored by default because it takes a minute in a debug build)
        let real = [0u32, 1, 41, 1023];
        let leaves = (0..1u32 << WOTS_HEIGHT)
            .map(|l| if real.contains(&l) { wots::leaf(&seed, &label, 2, l) } else { k256(&[b"stand-in", &l.to_le_bytes()]) })
            .collect();
        let tree = wots::tree_from_leaves(leaves);
        let root = wots::root(&tree);
        let m = wots_msg(&[1; 32], &label, 2, 41, &[5; 32], 1000);
        for leaf in real {
            let sig = wots::sign(&seed, &label, 2, leaf, &m);
            let path = wots::path(&tree, leaf);
            assert!(wots_verify(&root, &label, 2, leaf, &m, &sig, &path));
            // another message, leaf, epoch or account fails
            let m2 = wots_msg(&[1; 32], &label, 2, 41, &[5; 32], 1001);
            assert!(!wots_verify(&root, &label, 2, leaf, &m2, &sig, &path));
            assert!(!wots_verify(&root, &label, 2, leaf ^ 1, &m, &sig, &path));
            assert!(!wots_verify(&root, &label, 3, leaf, &m, &sig, &path));
            assert!(!wots_verify(&root, &[4; 32], 2, leaf, &m, &sig, &path));
            let mut bad = sig.clone(); bad[5] ^= 1;
            assert!(!wots_verify(&root, &label, 2, leaf, &m, &bad, &path));
        }
    }

    #[test]
    #[ignore]
    fn wots_full_tree() {
        let (seed, label) = (b"s".to_vec(), [1u8; 32]);
        let tree = wots::tree(&seed, &label, 0);
        let m = [9u8; 32];
        let sig = wots::sign(&seed, &label, 0, 700, &m);
        assert!(wots_verify(&wots::root(&tree), &label, 0, 700, &m, &sig, &wots::path(&tree, 700)));
    }

    /// apply() checks device indexes at the write, whoever built the action, and changes nothing when it refuses.
    #[test]
    fn apply_refuses_out_of_range_devices() {
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::AddDevice { d: 3, root: [7; N] }).unwrap();
        let before = d.clone();
        for k in [DEVICES as u8, 9, 255] {
            assert_eq!(apply(&mut d, &Kind::AddDevice { d: k, root: [1; N] }), Err(GuardError::NoDevice));
            assert_eq!(apply(&mut d, &Kind::RevokeDevice { d: k }), Err(GuardError::NoDevice));
            assert_eq!(apply(&mut d, &Kind::Batch(vec![Kind::RevokeDevice { d: k }])), Err(GuardError::NoDevice));
            assert_eq!(d, before);
        }
        // a region shorter than the guard is refused, not indexed
        assert_eq!(apply(&mut vec![0u8; LEN - 1], &Kind::RevokeDevice { d: 0 }), Err(GuardError::NoDevice));
    }

    /// Two lamport expectations on the account, in either order: the counted outflow is at least the largest drop the
    /// programs' after-call check would let through (every expectation enforced), never less.
    #[test]
    fn bound_out_never_undercounts() {
        let e = |min: i64, max: i64| Expect { account: VAULT, what: EXPECT_LAMPORTS, min, max };
        let other = Expect { account: [3; 32], what: EXPECT_LAMPORTS, min: -1_000_000, max: 0 };
        for (a, b) in [((-500, 0), (-200, 10)), ((-200, 10), (-500, 0)), ((-50, 50), (100, 200)), ((0, 0), (-900, 0))] {
            for list in [vec![e(a.0, a.1), e(b.0, b.1)], vec![other.clone(), e(a.0, a.1), e(b.0, b.1)]] {
                let counted = bound_out(&list, &VAULT).unwrap();
                // the largest drop that passes every check: d >= max(min_i), and a drop only when that is negative
                let allowed = list.iter().filter(|x| x.account == VAULT).map(|x| x.min).max().unwrap().min(0).unsigned_abs();
                assert!(counted >= allowed, "{list:?}: counted {counted} < allowed {allowed}");
            }
        }
        // an expectation on another account or on tokens is not a bound on the account's lamports
        assert_eq!(bound_out(&[other.clone()], &VAULT), None);
        assert_eq!(bound_out(&[Expect { account: VAULT, what: crate::EXPECT_TOKEN, min: -5, max: 0 }], &VAULT), None);
    }
}
