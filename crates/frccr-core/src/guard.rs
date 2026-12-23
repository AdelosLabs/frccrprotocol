//! The guard: hold and veto, and the protections built on it (docs/GUARD.md).
//!
//! The guard is a fixed region at the end of the vault. Both programs keep it as plain bytes and call only these
//! functions on it, so the two builds cannot drift apart. A region of zeros is "no policy, nothing configured": an
//! account grown by `migrate` behaves exactly as before.
//!
//! Nothing here reads the clock or the accounts; the programs pass the slot and the account bytes in, which keeps every
//! function a pure step of the state machine proved in `proofs/ec/HoldVeto.ec`.

use crate::{h, Digest, Expect, Kind, EXPECT_LAMPORTS, EXPECT_TOKEN, N};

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
///
/// The allow list has two jobs (GUARD.md section 9): it limits who a Transfer may pay, where an empty list limits
/// nobody, and it names the programs a call may reach, where an empty list names none. An entry the list did not have
/// loosens the second job even when it tightens the first (a first entry turns "pay anyone" into "pay one address",
/// and also lets calls reach it), so every new entry waits out the hold, the first included. Removing every entry
/// loosens the first job, so a non-empty list never becomes empty at once either. Modelled as `SetPolicy` in
/// `proofs/ec/Policy.ec`; test `a_new_allow_list_entry_is_held_even_the_first`.
fn tightens(g: View, cap: u64, window: u64, hold: u64, d0: u64, allow: &[[u8; 32]], off: bool) -> bool {
    if !g.active() { return true; } // from no policy, any policy (or none) is at least as tight
    if off { return false; }
    let old: Vec<[u8; 32]> = g.allow().collect();
    let allow_ok = allow.iter().all(|a| old.contains(a)) && (old.is_empty() || !allow.is_empty());
    cap <= g.cap() && window >= g.window() && hold >= g.hold() && d0 >= g.d0() && allow_ok
}

/// The most an action may tip its submitter, in all, and still run at once while an allow list is set: a tip goes to
/// whoever submits the transaction, so a larger one is a payment the list never sees. 0.0001 SOL, about twenty
/// ordinary transaction fees.
pub const TIP_FREE: u64 = 100_000;

fn tips(k: &Kind) -> u64 {
    match k {
        Kind::Tip { lamports } => *lamports,
        Kind::Batch(items) => items.iter().fold(0u64, |t, it| t.saturating_add(tips(it))),
        Kind::Solo(inner) | Kind::Bound { inner, .. } => tips(inner),
        _ => 0,
    }
}

/// Walk an action: its outflow, and whether anything in it is never inside the policy.
/// `cleared`: the call cleared `snapshot`, and this many lamports of wrapped SOL may leave with it (section 8).
fn walk(g: View, k: &Kind, vault: &[u8; 32], bound: Option<u64>, cleared: Option<u64>, out: &mut u64, never: &mut bool) {
    let listed = g.allow().next().is_some();
    let allowed = |to: &[u8; 32]| !listed || g.allow().any(|x| x == *to);
    match k {
        Kind::Transfer { to, lamports } => { *out = out.saturating_add(*lamports); if !allowed(to) { *never = true; } }
        Kind::Tip { lamports } => *out = out.saturating_add(*lamports),
        // a call to another program runs with the account signing, so it can reach whatever the account is the
        // authority of (its tokens, a token account's owner or delegate, authorities it holds elsewhere), which no
        // lamport count values: under a policy it is held, unless `snapshot` cleared every account it is passed and
        // `after` will check them once it ran. A bound says what it may take, counted now or when the held action
        // executes (GUARD.md section 8)
        Kind::Invoke { .. } => {
            if let Some(b) = bound { *out = out.saturating_add(b); }
            if cleared.is_none() { *never = true; }
        }
        // a session key pays any address, so while a list limits who the everyday key may pay a grant waits out
        // the hold like a transfer to an address off the list (GUARD.md section 9)
        Kind::SessionGrant { cap, .. } | Kind::SessionGrantFalcon { cap, .. } | Kind::SessionGrantWots { cap, .. } => {
            *out = out.saturating_add(*cap);
            if listed { *never = true; }
        }
        Kind::SessionRevoke | Kind::Noop | Kind::RevokeDevice { .. } | Kind::Veto => {}
        Kind::SetPolicy { cap, window, hold, d0, allow, off } => if !tightens(g, *cap, *window, *hold, *d0, allow, *off) { *never = true },
        Kind::Rotate { .. } | Kind::SetGuardians { .. } | Kind::SetDuress { .. } | Kind::SetHeir { .. } | Kind::AddDevice { .. } => *never = true,
        Kind::Batch(items) => for it in items { walk(g, it, vault, bound, cleared, out, never) },
        Kind::Solo(inner) => walk(g, inner, vault, bound, cleared, out, never),
        // an Invoke counts once at the bound's worst case, however many the inner action holds; a cleared call's
        // worst case adds the wrapped SOL its bound lets go
        Kind::Bound { expect, inner } => {
            let b = match cleared {
                Some(w) => Some(bound_out(expect, vault).unwrap_or(0).saturating_add(w)),
                None => bound_out(expect, vault),
            };
            let mut inner_out = 0u64;
            walk(g, inner, vault, b, cleared, &mut inner_out, never);
            *out = out.saturating_add(match b { Some(b) if contains_invoke(inner) => inner_out.max(b), _ => inner_out });
        }
    }
}

/// A Bound anywhere but at the top. The decoder never produces one (`decode_kind`), and `classify_with` holds one if
/// it is ever handed one, so the counting never relies on the decoder and `proofs/ec/Bound.ec`'s grammar (a Bound at
/// the top only) covers every action that runs at once.
fn nested_bound(k: &Kind) -> bool {
    fn any_bound(k: &Kind) -> bool {
        match k {
            Kind::Bound { .. } => true,
            Kind::Batch(items) => items.iter().any(any_bound),
            Kind::Solo(inner) => any_bound(inner),
            _ => false,
        }
    }
    match k {
        Kind::Bound { inner, .. } | Kind::Solo(inner) => any_bound(inner),
        Kind::Batch(items) => items.iter().any(any_bound),
        _ => false,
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
    walk(g, kind, vault, None, None, &mut out, &mut never);
    out
}

/// Decide what a revealed action does. `recovery` is true on the recovery track, whose rotations already waited.
pub fn classify(g: View, kind: &Kind, recovery: bool, slot: u64, vault: &[u8; 32]) -> Verdict {
    classify_with(g, kind, recovery, slot, vault, None)
}

/// `classify`, for an action whose calls `snapshot` cleared (`cleared`: its `Cleared::native`). A clearance counts
/// only for a top-level `Bound` on an unlocked account; anywhere else the calls are held as by `classify`.
pub fn classify_with(g: View, kind: &Kind, recovery: bool, slot: u64, vault: &[u8; 32], cleared: Option<u64>) -> Verdict {
    if recovery { return Verdict::Execute { out: 0 }; }
    if !g.active() && !g.locked() { return Verdict::Execute { out: 0 }; }
    let cleared = cleared.filter(|_| !g.locked() && matches!(kind, Kind::Bound { .. }));
    let (mut out, mut never) = (0u64, false);
    walk(g, kind, vault, None, cleared, &mut out, &mut never);
    if nested_bound(kind) { never = true; }
    if g.allow().next().is_some() && tips(kind) > TIP_FREE { never = true; }
    if g.locked() { return if out > 0 || never { Verdict::Hold } else { Verdict::Execute { out: 0 } }; }
    if never { return Verdict::Hold; }
    let (_, spent) = window_now(g, slot);
    if spent.saturating_add(out) > g.cap() { Verdict::Hold } else { Verdict::Execute { out } }
}

// ---------------------------------------------------------------- the precise call rule (GUARD.md section 8)

pub const TOKEN_PROGRAM: [u8; 32] = [6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169];
pub const TOKEN_2022_PROGRAM: [u8; 32] = [6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252];
pub const SYSTEM_PROGRAM: [u8; 32] = [0; 32];
/// The wrapped SOL mint, So11111111111111111111111111111111111111112.
pub const NATIVE_MINT: [u8; 32] = [6, 155, 136, 87, 254, 171, 129, 132, 251, 104, 127, 99, 70, 24, 192, 53, 218, 196, 57, 220, 26, 235, 59, 85, 152, 160, 240, 0, 0, 0, 0, 1];
pub const TAG_SNAP: &[u8] = b"frccr.v3.snap\0";
/// A token account: mint 0..32, owner 32..64, amount 64..72, delegate (COption) 72..108, close authority 129..165.
const TOKEN_ACCOUNT_LEN: usize = 165;

/// One account a call is passed, as the program reads it, before or after the call.
#[derive(Clone, Copy)]
pub struct Seen<'a> { pub key: [u8; 32], pub owner: [u8; 32], pub writable: bool, pub exec: bool, pub lamports: u64, pub data: &'a [u8] }

/// What `snapshot` keeps of an account a cleared call is passed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Snap {
    /// A token account holding the vault's key: after the call it keeps every byte but its amount (`rest`), the
    /// amount does not fall (wrapped SOL: by at most `drop`), and neither do the lamports beyond a wrapped amount.
    Held { key: [u8; 32], rest: Digest, amt: u64, base: u64, nat: bool, drop: u64 },
    /// A writable account the vault holds no authority of: if the call puts it under the vault's key, it must come clean.
    Free { key: [u8; 32] },
}

impl Snap { fn key(&self) -> &[u8; 32] { match self { Snap::Held { key, .. } | Snap::Free { key } => key } } }

/// A call that may run inside the policy: what to check after it, and the wrapped SOL it may spend.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cleared { pub snaps: Vec<Snap>, pub native: u64 }

/// Does the account's data mention the key, at any offset? Deliberately broad: a mention the guard cannot place in an
/// authority field it follows gets the call held (`snapshot`), so a stray match can only hold a call, never clear one.
/// A key a program keeps in another form (hashed, or as a seed of an address) is not a mention; such a program is kept
/// out by the owner and program rules instead, unless it is on the allow list.
fn holds_key(d: &[u8], k: &[u8; 32]) -> bool { d.len() >= 32 && d.windows(32).any(|w| w == k) }
/// The key as one of a plain token account's authorities: owner (32..64), delegate (72..76 tag, 76..108) or close
/// authority (129..133 tag, 133..165).
fn token_authority(d: &[u8], k: &[u8; 32]) -> bool {
    d[32..64] == *k || (u32_at(d, 72) == 1 && d[76..108] == *k) || (u32_at(d, 129) == 1 && d[133..165] == *k)
}
fn is_token(owner: &[u8; 32]) -> bool { *owner == TOKEN_PROGRAM || *owner == TOKEN_2022_PROGRAM }
/// A multisig of either token program: 355 bytes. Token-2022 never sizes an extended account to it, so the length alone
/// tells a multisig apart, as Token-2022's own account check does.
const MULTISIG_LEN: usize = 355;
/// A token account and nothing else: not a mint, not a multisig (Token-2022 marks an extended account with 2 at 165,
/// and a multisig's sixth signer key covers that byte, so its length is checked first).
fn plain_account(owner: &[u8; 32], d: &[u8]) -> bool {
    is_token(owner) && (d.len() == TOKEN_ACCOUNT_LEN
        || (*owner == TOKEN_2022_PROGRAM && d.len() > TOKEN_ACCOUNT_LEN && d.len() != MULTISIG_LEN && d[TOKEN_ACCOUNT_LEN] == 2
            && account_extensions_ok(&d[TOKEN_ACCOUNT_LEN + 1..])))
}
/// Token-2022's account-side extensions (`ExtensionType` 2, 5, 7, 8, 11, 13, 15, 17, 27: transfer fee amount,
/// confidential transfer account, immutable owner, memo transfer, CPI guard, non-transferable account, transfer hook
/// account, confidential transfer fee amount, pausable account). None names an authority: a token account's only
/// authorities are its owner, delegate and close authority. Whatever a call does to them, `after` sees it, since it
/// keeps every byte past the amount.
const ACCOUNT_EXTENSIONS: [u16; 9] = [2, 5, 7, 8, 11, 13, 15, 17, 27];
/// Walk the extensions as Token-2022 does (type u16, length u16, value; a type of 0 or too few bytes for a type ends
/// the list), and accept only well-formed entries of account-side types. A mint's extension, or a type this code does
/// not know, makes the account something other than a plain token account, so a call touching it is held.
fn account_extensions_ok(tlv: &[u8]) -> bool {
    let mut p = 0usize;
    loop {
        if tlv.len() < p + 2 { return true; }
        let t = u16::from_le_bytes([tlv[p], tlv[p + 1]]);
        if t == 0 { return true; }
        if tlv.len() < p + 4 || !ACCOUNT_EXTENSIONS.contains(&t) { return false; }
        let n = u16::from_le_bytes([tlv[p + 2], tlv[p + 3]]) as usize;
        p += 4;
        if tlv.len() < p + n { return false; }
        p += n;
    }
}
/// The loaders that own every program account: BPF loaders 1 and 2, the upgradeable loader, Loader v4, and the
/// native loader.
const LOADERS: [[u8; 32]; 5] = [
    [2, 168, 246, 145, 78, 136, 161, 107, 189, 35, 149, 133, 95, 100, 4, 217, 180, 244, 86, 183, 130, 27, 176, 20, 87, 73, 66, 140, 0, 0, 0, 0],
    [2, 168, 246, 145, 78, 136, 161, 110, 57, 90, 225, 40, 148, 143, 250, 105, 86, 147, 55, 104, 24, 221, 71, 67, 82, 33, 243, 198, 0, 0, 0, 0],
    [2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61, 22, 193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0],
    [5, 18, 180, 17, 81, 81, 227, 122, 173, 10, 139, 197, 211, 136, 46, 123, 127, 218, 76, 243, 210, 192, 40, 200, 207, 131, 54, 24, 0, 0, 0, 0],
    [5, 135, 132, 191, 20, 139, 164, 40, 47, 176, 18, 87, 72, 136, 169, 241, 83, 160, 125, 173, 247, 101, 192, 69, 92, 154, 151, 3, 128, 0, 0, 0],
];
/// A program, or something a loader owns: the executable flag, or a loader as owner, so the check does not lean on
/// the flag alone (proposals exist to retire it). A loader also owns non-program accounts (an upgradeable program's
/// data account, a buffer); those count too, which only holds more calls.
fn is_program(s: &Seen) -> bool { s.exec || LOADERS.contains(&s.owner) }
/// A program a cleared call may reach: System, SPL Token, Token-2022, or one on the allow list.
fn program_ok(g: View, p: &[u8; 32]) -> bool { *p == SYSTEM_PROGRAM || is_token(p) || g.allow().any(|a| a == *p) }
fn rest_of(s: &Seen) -> Digest { h(TAG_SNAP, &[&s.owner, &s.data[..64], &s.data[72..]]) }

/// Clear the accounts of a policy-bound call (`seen`: every account its Invokes are passed, in any order, the vault
/// included), or say it must be held (None).
///
/// It is held when a call invokes a program, or is passed a program account (`is_program`), that is not System, SPL Token,
/// Token-2022 or on the allow list (`calls`: the programs the Invokes name). A program can call only programs whose
/// accounts it is given, so this bounds every program the vault's signature reaches, and a program that keeps the
/// vault's deposits at an address derived from the vault's key (an escrow, a vesting or staking vault) cannot be
/// reached unless it is on the list. It is also held when an account other than a plain token account holds the
/// vault's key (a mint, a multisig, a nonce, a program's own account: an authority the guard cannot follow), or when
/// a writable account is owned by a program that is neither System, SPL Token, Token-2022, FR-CCR (`program`) nor on
/// the allow list. Putting a program on the allow list states that it recognises the vault's signature only through
/// keys stored in accounts it is passed. A
/// writable wrapped SOL account of the vault's needs an `EXPECT_TOKEN` bound on it: its first one's `min` is what it
/// may lose, counted against the window as lamports. Proved as `CallIn` in `proofs/ec/HoldVeto.ec`.
pub fn snapshot(g: View, vault: &[u8; 32], program: &[u8; 32], expect: &[Expect], seen: &[Seen], calls: &[[u8; 32]]) -> Option<Cleared> {
    if !g.active() || g.locked() { return None; }
    if calls.is_empty() || !calls.iter().all(|p| program_ok(g, p)) { return None; }
    if seen.iter().any(|s| is_program(s) && !program_ok(g, &s.key)) { return None; }
    let mut snaps: Vec<Snap> = Vec::new();
    let mut native = 0u64;
    for (q, s) in seen.iter().enumerate() {
        if s.key == *vault || snaps.iter().any(|x| x.key() == &s.key) { continue; }
        let writable = seen.iter().any(|t| t.key == s.key && t.writable);
        if q != seen.iter().position(|t| t.key == s.key).unwrap_or(q) { continue; }
        if holds_key(s.data, vault) {
            // the key must be an authority the guard follows: anywhere else in the account it is a meaning the
            // guard cannot read, and the call is held
            if !plain_account(&s.owner, s.data) || !token_authority(s.data, vault) { return None; }
            if !writable { continue; } // the runtime keeps a read-only account as it is
            let nat = s.data[..32] == NATIVE_MINT;
            let amt = u64_at(s.data, 64);
            let drop = if nat {
                expect.iter().find(|e| e.account == s.key && e.what == EXPECT_TOKEN)?.min.min(0).unsigned_abs()
            } else { 0 };
            native = native.checked_add(drop)?;
            let base = if nat { s.lamports.checked_sub(amt)? } else { s.lamports };
            snaps.push(Snap::Held { key: s.key, rest: rest_of(s), amt, base, nat, drop });
            continue;
        }
        if !writable { continue; }
        let allowed = g.allow().any(|a| a == s.owner);
        if !(is_token(&s.owner) || s.owner == SYSTEM_PROGRAM || s.owner == *program || allowed) { return None; }
        snaps.push(Snap::Free { key: s.key });
    }
    Some(Cleared { snaps, native })
}

/// The programs a top-level `Bound`'s calls invoke, for `snapshot`. Empty for any other action.
pub fn call_programs(kind: &Kind) -> Vec<[u8; 32]> {
    fn go(k: &Kind, out: &mut Vec<[u8; 32]>) {
        match k {
            Kind::Invoke { program, .. } => out.push(*program),
            Kind::Batch(items) => for it in items { go(it, out) },
            Kind::Solo(inner) => go(inner, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    if let Kind::Bound { inner, .. } = kind { go(inner, &mut out); }
    out
}

/// The accounts a top-level `Bound`'s calls are passed, as (key, writable), for `snapshot` and `after`. Empty for any
/// other action, which `classify` then holds as before.
pub fn call_accounts(kind: &Kind) -> Vec<([u8; 32], bool)> {
    fn go(k: &Kind, out: &mut Vec<([u8; 32], bool)>) {
        match k {
            Kind::Invoke { metas, .. } => out.extend(metas.iter().map(|m| (m.pubkey, m.is_writable))),
            Kind::Batch(items) => for it in items { go(it, out) },
            Kind::Solo(inner) => go(inner, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    if let Kind::Bound { inner, .. } = kind { if contains_invoke(inner) { go(inner, &mut out); } }
    out
}

/// After a cleared call: does every account keep what `snapshot` asked of it? (`seen`: the same accounts, read now.)
pub fn after(c: &Cleared, vault: &[u8; 32], seen: &[Seen]) -> bool {
    c.snaps.iter().all(|snap| {
        let Some(s) = seen.iter().find(|s| s.key == *snap.key()) else { return false };
        match snap {
            Snap::Held { rest, amt, base, nat, drop, .. } => {
                if !plain_account(&s.owner, s.data) || rest_of(s) != *rest { return false; }
                let now = u64_at(s.data, 64);
                let floor = if *nat { amt.saturating_sub(*drop) } else { *amt };
                let left = if *nat { s.lamports.checked_sub(now) } else { Some(s.lamports) };
                now >= floor && left.is_some_and(|l| l >= *base)
            }
            // an account the call hands to the vault carries no delegate and no close authority but the vault's
            Snap::Free { .. } => {
                if !(is_token(&s.owner) && s.data.len() >= TOKEN_ACCOUNT_LEN && s.data[32..64] == *vault) { return true; }
                plain_account(&s.owner, s.data) && u32_at(s.data, 72) == 0
                    && (u32_at(s.data, 129) == 0 || s.data[133..165] == *vault)
            }
        }
    })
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
        for (k, &d) in dg.iter().enumerate().take(WOTS_LEN) { out.extend_from_slice(&wots_climb(label, epoch, leaf, k as u8, 0, d, sk(seed, leaf, k as u8))); }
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

    // ---- the precise call rule (section 8; `CallIn` in proofs/ec/HoldVeto.ec)

    const AMM: [u8; 32] = [9; 32];
    const POOL_AUTH: [u8; 32] = [8; 32];
    const MINT: [u8; 32] = [5; 32];

    fn token_account(mint: [u8; 32], owner: [u8; 32], amount: u64) -> Vec<u8> {
        let mut d = vec![0u8; 165];
        d[..32].copy_from_slice(&mint);
        d[32..64].copy_from_slice(&owner);
        d[64..72].copy_from_slice(&amount.to_le_bytes());
        d[108] = 1; // initialized
        d
    }
    fn allowing(cap: u64, allow: Vec<[u8; 32]>) -> Vec<u8> {
        let mut d = vec![0u8; LEN];
        apply(&mut d, &Kind::SetPolicy { cap, window: 50, hold: 20, d0: 0, allow, off: false }).unwrap();
        d
    }
    fn seen<'a>(key: u8, owner: [u8; 32], writable: bool, lamports: u64, data: &'a [u8]) -> Seen<'a> {
        Seen { key: [key; 32], owner, writable, exec: false, lamports, data }
    }
    const RENT: u64 = 2_039_280;

    /// A swap's accounts: the vault's wrapped SOL in (10), its token account out (11), the pool's two vaults (12, 13)
    /// and its state (14, owned by AMM), plus the vault itself.
    fn swap_accounts<'a>(wsol: &'a [u8], tok: &'a [u8], pv0: &'a [u8], pv1: &'a [u8], state: &'a [u8], wsol_amt: u64) -> Vec<Seen<'a>> {
        vec![Seen { key: VAULT, owner: [4; 32], writable: true, exec: false, lamports: 9_000_000, data: &[] },
             seen(10, TOKEN_PROGRAM, true, RENT + wsol_amt, wsol), seen(11, TOKEN_PROGRAM, true, RENT, tok),
             seen(12, TOKEN_PROGRAM, true, RENT, pv0), seen(13, TOKEN_PROGRAM, true, RENT, pv1), seen(14, AMM, true, 1, state)]
    }
    fn swap_bound(min: i64) -> Kind {
        Kind::Bound { expect: vec![Expect { account: [10; 32], what: EXPECT_TOKEN, min, max: 0 }],
                      inner: Box::new(Kind::Invoke { program: AMM, metas: vec![], data: vec![] }) }
    }

    #[test]
    fn a_cleared_swap_runs_inside_the_policy_and_counts_its_wrapped_sol() {
        let g = allowing(5_000_000, vec![AMM]);
        let (wsol, tok) = (token_account(NATIVE_MINT, VAULT, 3_000_000), token_account(MINT, VAULT, 0));
        let (pv0, pv1, state) = (token_account(NATIVE_MINT, POOL_AUTH, 1 << 40), token_account(MINT, POOL_AUTH, 1 << 40), vec![1u8; 600]);
        let acc = swap_accounts(&wsol, &tok, &pv0, &pv1, &state, 3_000_000);
        let c = snapshot(View(&g), &VAULT, &[4; 32], &[Expect { account: [10; 32], what: EXPECT_TOKEN, min: -1_000_000, max: 0 }], &acc, &[AMM]).unwrap();
        assert_eq!(c.native, 1_000_000);
        assert_eq!(classify_with(View(&g), &swap_bound(-1_000_000), false, 1, &VAULT, Some(c.native)), Verdict::Execute { out: 1_000_000 });
        // over the cap it is held, and without a clearance it is held as before
        assert_eq!(classify_with(View(&g), &swap_bound(-9_000_000), false, 1, &VAULT, Some(9_000_000)), Verdict::Hold);
        assert_eq!(classify(View(&g), &swap_bound(-1_000_000), false, 1, &VAULT), Verdict::Hold);
        // the swap as it should land: 1,000,000 wrapped SOL out, tokens in, the pool's accounts move freely
        let (wsol2, tok2) = (token_account(NATIVE_MINT, VAULT, 2_000_000), token_account(MINT, VAULT, 777));
        let (pv0b, pv1b, state2) = (token_account(NATIVE_MINT, POOL_AUTH, (1 << 40) + 1_000_000), token_account(MINT, POOL_AUTH, (1 << 40) - 777), vec![2u8; 600]);
        assert!(after(&c, &VAULT, &swap_accounts(&wsol2, &tok2, &pv0b, &pv1b, &state2, 2_000_000)));
        // more wrapped SOL than the bound lets go
        let wsol3 = token_account(NATIVE_MINT, VAULT, 1_999_999);
        assert!(!after(&c, &VAULT, &swap_accounts(&wsol3, &tok2, &pv0b, &pv1b, &state2, 1_999_999)));
        // the token account's amount falls, or it gets a delegate, or it is closed
        let tok_fell = token_account(MINT, VAULT, 0);
        let mut tok_delegated = token_account(MINT, VAULT, 777); tok_delegated[72] = 1; tok_delegated[76..108].copy_from_slice(&[3; 32]);
        for t in [&tok_delegated[..], &[][..]] {
            assert!(!after(&c, &VAULT, &swap_accounts(&wsol2, t, &pv0b, &pv1b, &state2, 2_000_000)));
        }
        let c2 = snapshot(View(&g), &VAULT, &[4; 32], &[Expect { account: [10; 32], what: EXPECT_TOKEN, min: -1_000_000, max: 0 }],
                          &swap_accounts(&wsol, &token_account(MINT, VAULT, 50), &pv0, &pv1, &state, 3_000_000), &[AMM]).unwrap();
        assert!(!after(&c2, &VAULT, &swap_accounts(&wsol2, &tok_fell, &pv0b, &pv1b, &state2, 2_000_000)));
    }

    #[test]
    fn calls_the_snapshot_cannot_follow_are_held() {
        let ex = [Expect { account: [10; 32], what: EXPECT_TOKEN, min: -1_000_000, max: 0 }];
        let (wsol, tok) = (token_account(NATIVE_MINT, VAULT, 3_000_000), token_account(MINT, VAULT, 0));
        let (pv0, pv1, state) = (token_account(NATIVE_MINT, POOL_AUTH, 1 << 40), token_account(MINT, POOL_AUTH, 1 << 40), vec![1u8; 600]);
        let acc = swap_accounts(&wsol, &tok, &pv0, &pv1, &state, 3_000_000);
        // the pool's program is not on the allow list, or no policy at all, or locked
        assert_eq!(snapshot(View(&allowing(5_000_000, vec![])), &VAULT, &[4; 32], &ex, &acc, &[AMM]), None);
        assert_eq!(snapshot(View(&vec![0u8; LEN]), &VAULT, &[4; 32], &ex, &acc, &[AMM]), None);
        let mut locked = allowing(5_000_000, vec![AMM]); locked[O_LOCK] = 1;
        assert_eq!(snapshot(View(&locked), &VAULT, &[4; 32], &ex, &acc, &[AMM]), None);
        assert_eq!(classify_with(View(&locked), &swap_bound(-1), false, 1, &VAULT, Some(1)), Verdict::Hold);
        let g = allowing(5_000_000, vec![AMM]);
        // the vault's wrapped SOL with no bound on it
        assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &[AMM]), None);
        // the vault's key in a mint (as mint authority), in a System account (a nonce), in the allowed program's state
        let mut mint = vec![0u8; 82]; mint[0] = 1; mint[4..36].copy_from_slice(&VAULT);
        let mut nonce = vec![0u8; 80]; nonce[8..40].copy_from_slice(&VAULT);
        let mut st = vec![1u8; 600]; st[100..132].copy_from_slice(&VAULT);
        for extra in [seen(20, TOKEN_PROGRAM, false, RENT, &mint), seen(21, SYSTEM_PROGRAM, true, RENT, &nonce), seen(22, AMM, false, 1, &st)] {
            let mut a = acc.clone(); a.push(extra);
            assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &ex, &a, &[AMM]), None);
        }
        // a call outside a top-level bound gets no clearance
        let bare = Kind::Invoke { program: AMM, metas: vec![], data: vec![] };
        assert_eq!(classify_with(View(&g), &bare, false, 1, &VAULT, Some(0)), Verdict::Hold);
    }

    #[test]
    fn a_call_to_a_program_off_the_list_is_held_whatever_its_accounts() {
        // An escrow keeps the vault's deposit in a token account whose authority is a PDA of the vault's key: the vault's
        // key is nowhere in that account, and every writable account is the token program's. The program it calls
        // decides; it is not on the list, so the call is held.
        const ESCROW: [u8; 32] = [77; 32];
        let deposit = token_account(MINT, [8; 32], 500_000_000);
        let thief = token_account(MINT, [3; 32], 0);
        let acc = vec![seen(40, TOKEN_PROGRAM, true, RENT, &deposit), seen(41, TOKEN_PROGRAM, true, RENT, &thief)];
        for g in [allowing(5_000_000, vec![]), allowing(5_000_000, vec![AMM])] {
            assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &[ESCROW]), None);
        }
        // the same call clears once its program is on the list: that is what the list states
        assert!(snapshot(View(&allowing(5_000_000, vec![ESCROW])), &VAULT, &[4; 32], &[], &acc, &[ESCROW]).is_some());
        // a listed program handed an unlisted program's account could call it: held too
        let g = allowing(5_000_000, vec![AMM]);
        let empty: [u8; 0] = [];
        let mut with_program = acc.clone();
        with_program.push(Seen { key: ESCROW, owner: [7; 32], writable: false, exec: true, lamports: 1, data: &empty });
        assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &with_program, &[AMM]), None);
        // and so is one whose executable flag is clear but which a loader owns
        let mut loader_owned = acc.clone();
        loader_owned.push(Seen { key: ESCROW, owner: LOADERS[2], writable: false, exec: false, lamports: 1, data: &empty });
        assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &loader_owned, &[AMM]), None);
        // System, the token programs and listed programs as accounts are fine
        let mut with_token = acc.clone();
        with_token.push(Seen { key: TOKEN_PROGRAM, owner: [7; 32], writable: false, exec: true, lamports: 1, data: &empty });
        with_token.push(Seen { key: AMM, owner: [7; 32], writable: false, exec: true, lamports: 1, data: &empty });
        assert!(snapshot(View(&g), &VAULT, &[4; 32], &[], &with_token, &[AMM]).is_some());
        // and a call with no program named is held
        assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &[]), None);
    }

    #[test]
    fn a_token_2022_multisig_never_passes_as_a_token_account() {
        // m = 1, n = 6, initialized, six signers from byte 3: the vault first, and a sixth whose key has 2 at its
        // third byte, which is byte 165 of the account, where an extended account's type byte sits
        let mut ms = vec![0u8; 355];
        ms[0] = 1; ms[1] = 6; ms[2] = 1;
        ms[3..35].copy_from_slice(&VAULT);
        for k in 1..6 { ms[3 + 32 * k..3 + 32 * (k + 1)].copy_from_slice(&[20 + k as u8; 32]); }
        ms[165] = 2;
        assert_eq!(&ms[3..35], &VAULT);
        assert!(!plain_account(&TOKEN_2022_PROGRAM, &ms));
        let g = allowing(5_000_000, vec![AMM]);
        let held = token_account(MINT, [44; 32], 1_000_000); // the multisig's token account
        let acc = vec![seen(43, TOKEN_2022_PROGRAM, false, RENT, &ms), seen(44, TOKEN_2022_PROGRAM, true, RENT, &held)];
        assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &[TOKEN_2022_PROGRAM]), None);
        // an extended Token-2022 account of any other length still counts as one
        let mut ext = token_account(MINT, VAULT, 5); ext.resize(170, 0); ext[165] = 2;
        assert!(plain_account(&TOKEN_2022_PROGRAM, &ext));
    }

    #[test]
    fn an_account_handed_to_the_vault_must_come_clean() {
        let g = allowing(5_000_000, vec![AMM]);
        let empty: [u8; 0] = [];
        let acc = vec![seen(30, SYSTEM_PROGRAM, true, 0, &empty)];
        let c = snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &[AMM]).unwrap();
        let clean = token_account(MINT, VAULT, 5);
        assert!(after(&c, &VAULT, &[seen(30, TOKEN_PROGRAM, true, RENT, &clean)]));
        let mut delegated = clean.clone(); delegated[72] = 1; delegated[76..108].copy_from_slice(&[3; 32]);
        let mut closable = clean.clone(); closable[129] = 1; closable[133..165].copy_from_slice(&[3; 32]);
        let mut closable_by_vault = clean.clone(); closable_by_vault[129] = 1; closable_by_vault[133..165].copy_from_slice(&VAULT);
        assert!(!after(&c, &VAULT, &[seen(30, TOKEN_PROGRAM, true, RENT, &delegated)]));
        assert!(!after(&c, &VAULT, &[seen(30, TOKEN_PROGRAM, true, RENT, &closable)]));
        assert!(after(&c, &VAULT, &[seen(30, TOKEN_PROGRAM, true, RENT, &closable_by_vault)]));
        // an account the check expects that is missing afterwards fails it
        assert!(!after(&c, &VAULT, &[]));
    }

    #[test]
    fn a_new_allow_list_entry_is_held_even_the_first() {
        // The everyday key lists an escrow program as the first entry, then empties a deposit the vault keeps there:
        // the listing waits out the hold, so the second step is held too.
        const ESCROW: [u8; 32] = [77; 32];
        let set = |allow: Vec<[u8; 32]>| Kind::SetPolicy { cap: 5_000_000, window: 50, hold: 20, d0: 0, allow, off: false };
        let none = allowing(5_000_000, vec![]);
        assert_eq!(classify(View(&none), &set(vec![ESCROW]), false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&none), &set(vec![]), false, 1, &VAULT), Verdict::Execute { out: 0 });
        let deposit = token_account(MINT, [8; 32], 500_000_000);
        let thief = token_account(MINT, [3; 32], 0);
        let acc = vec![seen(40, TOKEN_PROGRAM, true, RENT, &deposit), seen(41, TOKEN_PROGRAM, true, RENT, &thief)];
        assert_eq!(snapshot(View(&none), &VAULT, &[4; 32], &[], &acc, &[ESCROW]), None);
        // with a list: a new entry is held, the same list or a smaller non-empty one runs, emptying it is held
        let one = allowing(5_000_000, vec![AMM, [1; 32]]);
        assert_eq!(classify(View(&one), &set(vec![AMM, ESCROW]), false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&one), &set(vec![ESCROW]), false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&one), &set(vec![[1; 32], AMM]), false, 1, &VAULT), Verdict::Execute { out: 0 });
        assert_eq!(classify(View(&one), &set(vec![AMM]), false, 1, &VAULT), Verdict::Execute { out: 0 });
        assert_eq!(classify(View(&one), &set(vec![]), false, 1, &VAULT), Verdict::Hold);
        // from no policy at all, any policy runs at once: nothing was limited before it
        assert_eq!(classify(View(&vec![0u8; LEN]), &set(vec![ESCROW]), false, 1, &VAULT), Verdict::Execute { out: 0 });
    }

    #[test]
    fn with_a_list_tips_and_session_grants_wait() {
        let listed = allowing(5_000_000, vec![[1; 32]]);
        let open = allowing(5_000_000, vec![]);
        let tip = |l| Kind::Tip { lamports: l };
        let grants = [Kind::SessionGrant { key: [3; 32], expires_slot: 9, cap: 4_000_000 },
                      Kind::SessionGrantFalcon { pk_hash: [3; 32], expires_slot: 9, cap: 4_000_000 },
                      Kind::SessionGrantWots { root: [3; 32], expires_slot: 9, cap: 4_000_000 }];
        // without a list a tip and a grant within the cap run, as before
        assert_eq!(classify(View(&open), &tip(4_000_000), false, 1, &VAULT), Verdict::Execute { out: 4_000_000 });
        for g in &grants { assert_eq!(classify(View(&open), g, false, 1, &VAULT), Verdict::Execute { out: 4_000_000 }); }
        // with a list: a grant waits, a tip above TIP_FREE in all waits, a small tip runs
        for g in &grants { assert_eq!(classify(View(&listed), g, false, 1, &VAULT), Verdict::Hold, "{g:?}"); }
        assert_eq!(classify(View(&listed), &tip(TIP_FREE + 1), false, 1, &VAULT), Verdict::Hold);
        assert_eq!(classify(View(&listed), &tip(TIP_FREE), false, 1, &VAULT), Verdict::Execute { out: TIP_FREE });
        let split = Kind::Batch(vec![tip(TIP_FREE), Kind::Transfer { to: [1; 32], lamports: 5 }, tip(1)]);
        assert_eq!(classify(View(&listed), &split, false, 1, &VAULT), Verdict::Hold);
        let paid = Kind::Batch(vec![Kind::Transfer { to: [1; 32], lamports: 5 }, tip(5_000)]);
        assert_eq!(classify(View(&listed), &paid, false, 1, &VAULT), Verdict::Execute { out: 5_005 });
    }

    #[test]
    fn a_bound_below_the_top_is_held() {
        let g = allowing(5_000_000, vec![AMM]);
        let inv = Kind::Invoke { program: AMM, metas: vec![], data: vec![] };
        let b = |min: i64, inner: Kind| Kind::Bound { expect: vec![Expect { account: VAULT, what: EXPECT_LAMPORTS, min, max: 0 }], inner: Box::new(inner) };
        for k in [b(-1, b(-1, inv.clone())), b(-1, Kind::Batch(vec![b(-1, inv.clone())])),
                  Kind::Batch(vec![b(-1, Kind::Noop)]), Kind::Solo(Box::new(b(0, Kind::Noop)))] {
            assert_eq!(classify_with(View(&g), &k, false, 1, &VAULT, Some(0)), Verdict::Hold, "{k:?}");
        }
        assert_eq!(classify_with(View(&g), &b(-1, Kind::Noop), false, 1, &VAULT, Some(0)), Verdict::Execute { out: 0 });
    }

    #[test]
    fn the_vault_key_counts_only_in_an_authority_field() {
        let g = allowing(5_000_000, vec![AMM]);
        let calls = [AMM];
        let one = |d: &[u8]| { let acc = vec![Seen { key: [50; 32], owner: TOKEN_PROGRAM, writable: true, exec: false, lamports: RENT, data: d }];
                               snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &calls) };
        // owner, delegate, close authority: followed, so the call clears and the account is checked afterwards
        let owned = token_account(MINT, VAULT, 9);
        let mut delegate = token_account(MINT, [8; 32], 9); delegate[72] = 1; delegate[76..108].copy_from_slice(&VAULT);
        let mut closer = token_account(MINT, [8; 32], 9); closer[129] = 1; closer[133..165].copy_from_slice(&VAULT);
        for d in [&owned, &delegate, &closer] {
            assert!(matches!(one(d).unwrap().snaps[..], [Snap::Held { .. }]));
        }
        // the key in a delegate slot whose tag says "none", or in the mint field: not an authority, so held
        let mut stale = token_account(MINT, [8; 32], 9); stale[76..108].copy_from_slice(&VAULT);
        let as_mint = token_account(VAULT, [8; 32], 9);
        for d in [&stale, &as_mint] { assert_eq!(one(d), None); }
        // Token-2022 extensions: account-side ones are fine, a mint's or an unknown one is not, nor a malformed list
        let ext = |entries: &[(u16, &[u8])], pad: usize| {
            let mut d = token_account(MINT, VAULT, 9); d.push(2);
            for (t, v) in entries { d.extend_from_slice(&t.to_le_bytes()); d.extend_from_slice(&(v.len() as u16).to_le_bytes()); d.extend_from_slice(v); }
            d.resize(d.len() + pad, 0); d
        };
        let good = ext(&[(7, &[]), (2, &[0; 8]), (11, &[1])], 3);
        assert!(plain_account(&TOKEN_2022_PROGRAM, &good));
        assert!(after(&one2022(&g, &good), &VAULT, &[Seen { key: [50; 32], owner: TOKEN_2022_PROGRAM, writable: true, exec: false, lamports: RENT, data: &good }]));
        for bad in [ext(&[(12, &[0; 32])], 0), ext(&[(7, &[]), (999, &[])], 0), ext(&[(2, &[0; 8])], 0)[..175].to_vec()] {
            assert!(!plain_account(&TOKEN_2022_PROGRAM, &bad));
            let acc = vec![Seen { key: [50; 32], owner: TOKEN_2022_PROGRAM, writable: true, exec: false, lamports: RENT, data: &bad }];
            assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &calls), None);
        }
        // an extension's bytes are kept: changing one after the call fails the check
        let mut changed = good.clone(); let at = changed.len() - 4; changed[at] = 0;
        assert!(!after(&one2022(&g, &good), &VAULT, &[Seen { key: [50; 32], owner: TOKEN_2022_PROGRAM, writable: true, exec: false, lamports: RENT, data: &changed }]));
    }
    fn one2022(g: &[u8], d: &[u8]) -> Cleared {
        let acc = vec![Seen { key: [50; 32], owner: TOKEN_2022_PROGRAM, writable: true, exec: false, lamports: RENT, data: d }];
        snapshot(View(g), &VAULT, &[4; 32], &[], &acc, &[AMM]).unwrap()
    }

    #[test]
    fn an_account_passed_twice_is_checked_once_as_writable() {
        // The same account named twice, read-only first and writable second (the runtime gives both the same data):
        // it is checked as writable, and once.
        let g = allowing(5_000_000, vec![AMM]);
        let tok = token_account(MINT, VAULT, 1_000);
        let acc = vec![seen(60, TOKEN_PROGRAM, false, RENT, &tok), seen(60, TOKEN_PROGRAM, true, RENT, &tok)];
        let c = snapshot(View(&g), &VAULT, &[4; 32], &[], &acc, &[AMM]).unwrap();
        assert_eq!(c.snaps.len(), 1);
        assert!(matches!(c.snaps[0], Snap::Held { amt: 1_000, .. }));
        let fell = token_account(MINT, VAULT, 999);
        assert!(!after(&c, &VAULT, &[seen(60, TOKEN_PROGRAM, false, RENT, &fell), seen(60, TOKEN_PROGRAM, true, RENT, &fell)]));
        assert!(after(&c, &VAULT, &[seen(60, TOKEN_PROGRAM, true, RENT, &tok)]));
        // writable first and read-only second: the same
        let acc2 = vec![seen(60, TOKEN_PROGRAM, true, RENT, &tok), seen(60, TOKEN_PROGRAM, false, RENT, &tok)];
        assert_eq!(snapshot(View(&g), &VAULT, &[4; 32], &[], &acc2, &[AMM]), Some(c));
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
        assert_eq!(bound_out(std::slice::from_ref(&other), &VAULT), None);
        assert_eq!(bound_out(&[Expect { account: VAULT, what: crate::EXPECT_TOKEN, min: -5, max: 0 }], &VAULT), None);
    }
}
