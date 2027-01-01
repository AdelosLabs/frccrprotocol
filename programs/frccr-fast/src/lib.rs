//! FR-CCR in Pinocchio. Same program id, instruction encoding (Anchor discriminators, Borsh arguments), account layout,
//! checks and error codes as `programs/frccr`, so the same client and the same end-to-end tests run against either
//! build. Measurement prototype: not deployed.
//!
//! What it does differently, and why each is safe:
//! - The vault is read and written in place at fixed offsets; nothing is deserialized or copied.
//! - The vault's address is not re-derived on every call. An account owned by this program whose first eight bytes are
//!   the Vault discriminator can only have been created by `register`, which creates it at the label's PDA; the stored
//!   bump is still used to sign.
//! - No log line per reveal. The `Authorized` event, the receipt indexers read, is emitted byte for byte as before.

use frccr_core as fr;
use frccr_core::guard;
use frccr_core::machine as m;
use pinocchio::{
    address::Address,
    cpi::{invoke_signed_with_slice, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    AccountView, ProgramResult,
};

pinocchio::entrypoint!(process);

// Who made this program, readable by anyone who looks at it on chain: the security.txt block explorers show, and the
// maker's mark. Only in the on-chain binary, so a crate that links this one as a library carries neither twice.
#[cfg(target_os = "solana")]
#[no_mangle]
#[used]
pub static SECURITY_TXT: &str = fr::SECURITY_TXT;
#[cfg(target_os = "solana")]
#[no_mangle]
#[used]
pub static FRCCR_MAKER: [u8; 20] = fr::MAKER;

/// The deployed program id (base58 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe).
pub const ID: Address = Address::new_from_array([
    0x4b, 0xdc, 0x81, 0x94, 0xf5, 0x5c, 0x52, 0x97, 0x97, 0x18, 0x63, 0xe6, 0x46, 0x73, 0x13, 0x63,
    0xfd, 0x20, 0xa9, 0x9c, 0xd3, 0xbd, 0xbd, 0x7f, 0x87, 0xd4, 0xbb, 0x8b, 0xf6, 0x86, 0x5a, 0xef,
]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
/// Vote111111111111111111111111111111111111111
const VOTE_PROGRAM: Address = Address::new_from_array([
    0x07, 0x61, 0x48, 0x1d, 0x35, 0x74, 0x74, 0xbb, 0x7c, 0x4d, 0x76, 0x24, 0xeb, 0xd3, 0xbd, 0xb3,
    0xd8, 0x35, 0x5e, 0x73, 0xd1, 0x10, 0x43, 0xfc, 0x0d, 0xa3, 0x53, 0x80, 0x00, 0x00, 0x00, 0x00,
]);

const MAX_M: usize = 8;
const RECENT: usize = 32;
const NONE: u64 = u64::MAX;
const MODE_MAIN: u8 = m::MODE_MAIN;
const MODE_RECOVERY: u8 = m::MODE_RECOVERY;
const MODE_FROZEN: u8 = m::MODE_FROZEN;
const SEED: &[u8] = b"frccr";
const FALLBACK_SLOTS: u64 = 32;
const SCHEME_ED25519: u8 = 0;
const SCHEME_FALCON512: u8 = 1;
const SCHEME_WOTS: u8 = 2;

const IX_REGISTER: [u8; 8] = [211, 124, 67, 15, 211, 194, 178, 240];
const IX_COMMIT: [u8; 8] = [223, 140, 142, 165, 229, 208, 156, 74];
const IX_REVEAL: [u8; 8] = [9, 35, 59, 190, 167, 249, 76, 115];
const IX_POKE: [u8; 8] = [46, 24, 16, 107, 212, 9, 17, 5];
const IX_SESSION: [u8; 8] = [130, 78, 36, 239, 227, 15, 9, 110];
const IX_SESSION_FALCON: [u8; 8] = [23, 150, 219, 85, 120, 126, 54, 188];
const IX_MIGRATE: [u8; 8] = [155, 234, 231, 146, 236, 158, 162, 30];
const IX_RECOVERY_CLAIM: [u8; 8] = [200, 48, 126, 180, 3, 209, 157, 158];
const IX_RECOVERY_FINISH: [u8; 8] = [187, 240, 250, 111, 19, 120, 123, 5];
const IX_EXECUTE_HELD: [u8; 8] = [172, 162, 62, 232, 48, 18, 43, 40];
const IX_VETO: [u8; 8] = [190, 152, 69, 226, 61, 150, 107, 215];
const IX_VETO_CHAIN: [u8; 8] = [25, 253, 136, 251, 14, 97, 234, 144];
const IX_HEIR_CLAIM: [u8; 8] = [223, 21, 58, 47, 152, 244, 240, 20];
const IX_HEIR_FINISH: [u8; 8] = [144, 19, 16, 2, 188, 186, 221, 107];
const IX_SESSION_WOTS: [u8; 8] = [218, 95, 58, 187, 22, 0, 197, 200];
const DISC_HELD: [u8; 8] = [46, 8, 96, 23, 131, 53, 182, 98];
const DISC_HELD_EXECUTED: [u8; 8] = [241, 140, 251, 90, 149, 97, 177, 149];
const DISC_VETOED: [u8; 8] = [68, 12, 174, 48, 226, 126, 86, 56];
const DISC_HEIR_CLAIMED: [u8; 8] = [109, 78, 43, 143, 178, 127, 248, 131];
const DISC_HEIR_CANCELLED: [u8; 8] = [225, 185, 77, 12, 85, 119, 136, 49];
const DISC_HEIR_PAID: [u8; 8] = [150, 13, 212, 26, 38, 254, 1, 9];
const TOKEN_PROGRAM: [u8; 32] = [6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169];
const TOKEN_2022_PROGRAM: [u8; 32] = [6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252];
const DISC_CLAIMED: [u8; 8] = [29, 59, 99, 47, 106, 248, 125, 116];
const DISC_CANCELLED: [u8; 8] = [191, 25, 236, 86, 25, 77, 117, 96];
const DISC_FINISHED: [u8; 8] = [70, 122, 15, 220, 36, 5, 171, 252];
/// As `programs/frccr`: a claim waits about seven days, or 30 slots for an account made for the local validator.
const RECOVERY_DELAY_SLOTS: u64 = 1_512_000;
const LOCALNET_RECOVERY_DELAY_SLOTS: u64 = 30;
/// SHA-256("solana-mainnet"): the only cluster tag a mainnet build registers.
#[cfg_attr(not(feature = "mainnet"), allow(dead_code))]
const MAINNET_CLUSTER: [u8; 32] = [56, 139, 86, 36, 199, 194, 146, 10, 0, 11, 33, 112, 93, 86, 128, 210, 75, 219, 185, 95, 110, 234, 44, 232, 57, 252, 163, 202, 113, 33, 94, 62];
const LOCALNET_CLUSTER: [u8; 32] = [191, 230, 23, 133, 55, 8, 104, 129, 237, 43, 76, 110, 87, 121, 197, 193, 226, 77, 88, 24, 37, 164, 88, 251, 63, 106, 83, 48, 240, 108, 28, 248];
const DISC_VAULT: [u8; 8] = [211, 8, 232, 43, 2, 152, 117, 119];
const DISC_AUTHORIZED: [u8; 8] = [118, 46, 103, 253, 101, 118, 6, 128];

// Vault layout (Anchor: discriminator, then the fields in declaration order, Borsh, no padding).
const O_LABEL: usize = 8;
const O_BUMP: usize = 40;
const O_PARAMS: usize = 41; // cluster 32, a_log2, m, dcom u32, drev u32, d0 u64, g u32, cap
const PARAMS_LEN: usize = 55;
const O_EPOCH: usize = 96;
const O_MODE: usize = 100;
const O_MAIN: usize = 101; // i u64, j u32, root 48
const O_REC: usize = 161;
const O_OPEN: usize = 221;
const O_CLEN: usize = 229;
const O_C: usize = 230;
const O_RECENT: usize = O_C + 48 * MAX_M; // 614
const O_RPOS: usize = O_RECENT + 16 * RECENT; // 1126
const O_SESSION: usize = O_RPOS + 1; // key 32, expires u64, cap u64, spent u64, scheme u8, seq u64
const O_CLAIM: usize = O_SESSION + 65; // u64, the slot a pending recovery claim started (0: none)
const O_GUARD: usize = O_CLAIM + 8; // 1200: the guard region (docs/GUARD.md), read only through frccr_core::guard
pub const SPACE: usize = O_GUARD + guard::LEN; // 1965

/// Error codes, numbered as Anchor numbers `programs/frccr`'s `E` (6000 onwards) and its framework checks.
#[derive(Clone, Copy)]
#[repr(u32)]
enum E {
    BadParams = 6000, Frozen, WrongTrack, NotCurrent, WindowClosed, Duplicate, WindowFull, NotRevealPhase, BadPath,
    BadCredential, NotCommitted, BadAction, DuplicateRequest, RecoveryOnlyRotates, AccountsMismatch, Insufficient,
    NoReentry, NotAVoteAccount, FinalityNotProven, NoSession, SessionExpired, SessionCap, SessionReplay,
    BadSessionSignature, NotAlone, ClaimPending, NoClaim, ClaimNotDue, RecoveryExhausted, HoldBusy, NotHeld, NotMature,
    Locked, BadChain, NoHeir, HeirNotDue, OutcomeOutOfBounds, NoAttemptToSpare, CallBrokeRule,
    // Anchor framework errors
    InstructionFallbackNotFound = 101, InstructionDidNotDeserialize = 102, ConstraintMut = 2000, ConstraintSeeds = 2006,
    AccountDiscriminatorNotFound = 3001, AccountDiscriminatorMismatch = 3002, AccountDidNotDeserialize = 3003,
    AccountNotEnoughKeys = 3005, AccountOwnedByWrongProgram = 3007,
    InvalidProgramId = 3008, AccountNotSigner = 3010,
}
impl From<E> for ProgramError {
    fn from(e: E) -> Self { ProgramError::Custom(e as u32) }
}
fn gerr(e: guard::GuardError) -> ProgramError {
    use guard::GuardError as G;
    match e {
        G::HoldBusy => E::HoldBusy, G::NotHeld => E::NotHeld, G::NotMature => E::NotMature, G::Locked => E::Locked,
        G::BadChain => E::BadChain, G::NoDevice => E::WrongTrack, G::NoHeir => E::NoHeir, G::HeirNotDue => E::HeirNotDue,
        G::ClaimPending => E::ClaimPending,
    }.into()
}
/// The pure rules' refusals, as this program's error codes.
fn merr(r: m::Refusal) -> ProgramError {
    use m::Refusal as R;
    match r {
        R::Frozen => E::Frozen, R::NoSession => E::NoSession, R::Expired => E::SessionExpired, R::Replay => E::SessionReplay,
        R::OverCap => E::SessionCap, R::WrongMode => E::WrongTrack, R::ClaimPending => E::ClaimPending, R::NoClaim => E::NoClaim,
        R::NotDue => E::ClaimNotDue, R::Exhausted => E::RecoveryExhausted,
    }.into()
}
/// `--features cu-trace`: log the compute left at each step of a reveal (a profiling build, never the measured one).
macro_rules! trace {
    ($s:expr) => {
        #[cfg(all(feature = "cu-trace", target_os = "solana"))]
        unsafe {
            pinocchio::syscalls::sol_log_($s.as_ptr(), $s.len() as u64);
            pinocchio::syscalls::sol_log_compute_units_();
        }
    };
}
macro_rules! require { ($c:expr, $e:expr) => { if !($c) { return Err($e.into()); } }; }

// ---------------------------------------------------------------- byte helpers

#[inline(always)] fn u32_at(d: &[u8], o: usize) -> u32 { u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) }
#[inline(always)] fn u64_at(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
#[inline(always)] fn put_u32(d: &mut [u8], o: usize, x: u32) { d[o..o + 4].copy_from_slice(&x.to_le_bytes()) }
#[inline(always)] fn put_u64(d: &mut [u8], o: usize, x: u64) { d[o..o + 8].copy_from_slice(&x.to_le_bytes()) }
#[inline(always)] fn arr<const K: usize>(d: &[u8], o: usize) -> [u8; K] { d[o..o + K].try_into().unwrap() }

/// A reader over instruction data that fails as Anchor does on short input.
struct Rd<'a> { d: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ProgramError> {
        let s = self.d.get(self.p..self.p.checked_add(n).ok_or(E::InstructionDidNotDeserialize)?).ok_or(E::InstructionDidNotDeserialize)?;
        self.p += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, ProgramError> { Ok(self.take(1)?[0]) }
    fn u32(&mut self) -> Result<u32, ProgramError> { Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap())) }
    fn u64(&mut self) -> Result<u64, ProgramError> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn a<const K: usize>(&mut self) -> Result<[u8; K], ProgramError> { Ok(self.take(K)?.try_into().unwrap()) }
}

// ---------------------------------------------------------------- the vault, in place

struct Vault<'a> { d: &'a mut [u8] }

#[derive(PartialEq, Eq)]
enum Phase { Idle, Open, Reveal, Dead }

impl<'a> Vault<'a> {
    fn label(&self) -> [u8; 32] { arr(self.d, O_LABEL) }
    fn bump(&self) -> u8 { self.d[O_BUMP] }
    fn params(&self) -> fr::Params {
        let o = O_PARAMS;
        fr::Params { cluster: arr(self.d, o), a_log2: self.d[o + 32], m: self.d[o + 33], dcom: u32_at(self.d, o + 34),
                     drev: u32_at(self.d, o + 38), d0: u64_at(self.d, o + 42), g: u32_at(self.d, o + 50), cap: self.d[o + 54] }
    }
    fn dcom(&self) -> u64 { u32_at(self.d, O_PARAMS + 34) as u64 }
    /// The tree height n (2^n attempts per cell). The stored byte also carries the shape bit, so nothing may shift
    /// by the byte itself: on a banded account that would be a shift by 144.
    fn height(&self) -> u8 { self.d[O_PARAMS + 32] & !(fr::SHAPE_BANDED | fr::SHAPE_STRICT) }
    fn strict(&self) -> bool { self.d[O_PARAMS + 32] & fr::SHAPE_STRICT != 0 }
    fn banded(&self) -> bool { self.d[O_PARAMS + 32] & fr::SHAPE_BANDED != 0 }
    fn attempts(&self) -> u64 { 1u64 << self.height() }
    /// The exact path length a reveal of attempt `j` must carry for this account's tree shape.
    fn path_len(&self, j: u32) -> Option<usize> {
        if self.banded() { fr::banded_path_len(j, self.height()) }
        else if u64::from(j) < self.attempts() { Some(self.height() as usize) } else { None }
    }
    /// The root `path` proves for attempt `cx.j` under this account's tree shape. Call after `path_len` has passed.
    fn proved_root(&self, cx: &fr::flat::CtxBytes, head: &fr::Digest, path: &[fr::Digest]) -> Option<fr::Digest> {
        if self.banded() { fr::flat::banded_root_from_path(cx, head, path, self.height()) }
        else { Some(fr::flat::root_from_path(cx, head, path)) }
    }
    fn drev(&self) -> u64 { u32_at(self.d, O_PARAMS + 38) as u64 }
    fn epoch(&self) -> u32 { u32_at(self.d, O_EPOCH) }
    fn mode(&self) -> u8 { self.d[O_MODE] }
    fn open_at(&self) -> u64 { u64_at(self.d, O_OPEN) }
    fn c_len(&self) -> usize { self.d[O_CLEN] as usize }
    fn c(&self, k: usize) -> &[u8] { &self.d[O_C + 48 * k..O_C + 48 * (k + 1)] }
    fn track_off(t: u8) -> usize { if t == fr::TRACK_RECOVERY { O_REC } else { O_MAIN } }
    fn g(&self) -> &[u8] { &self.d[O_GUARD..O_GUARD + guard::LEN] }
    fn gm(&mut self) -> &mut [u8] { &mut self.d[O_GUARD..O_GUARD + guard::LEN] }
    /// A track's (i, j, root): main, recovery, or an active device branch.
    fn get_track(&self, t: u8) -> Option<(u64, u32, [u8; 48])> {
        match t {
            fr::TRACK_MAIN | fr::TRACK_RECOVERY => { let o = Self::track_off(t); Some((u64_at(self.d, o), u32_at(self.d, o + 8), arr(self.d, o + 12))) }
            _ => guard::device_of(t).and_then(|d| guard::View(self.g()).device(d)),
        }
    }
    fn t_i(&self, t: u8) -> u64 { u64_at(self.d, Self::track_off(t)) }
    fn t_j(&self, t: u8) -> u32 { u32_at(self.d, Self::track_off(t) + 8) }
    fn t_root(&self, t: u8) -> &[u8] { let o = Self::track_off(t) + 12; &self.d[o..o + 48] }
    fn set_track(&mut self, t: u8, i: u64, j: u32, root: &[u8; 48]) {
        if let Some(d) = guard::device_of(t) { guard::set_device(self.gm(), d, i, j, root); return; }
        let o = Self::track_off(t);
        put_u64(self.d, o, i);
        put_u32(self.d, o + 8, j);
        self.d[o + 12..o + 60].copy_from_slice(root);
    }
    /// The track whose attempt the open window belongs to.
    fn open_track(&self) -> u8 { if self.mode() == MODE_RECOVERY { fr::TRACK_RECOVERY } else { guard::View(self.g()).open_track() } }
    /// deposit(j), with the policy's deposit floor in place of d0 when it is higher.
    fn deposit(&self, j: u32) -> u64 {
        let mut p = self.params();
        let g = guard::View(self.g());
        if g.active() && g.d0() > p.d0 { p.d0 = g.d0(); }
        p.deposit(j)
    }

    fn require_current(&self, track: u8, i: u64, j: u32) -> ProgramResult {
        require!(self.mode() != MODE_FROZEN, E::Frozen);
        let ok = if self.mode() == MODE_RECOVERY { track == fr::TRACK_RECOVERY } else { track != fr::TRACK_RECOVERY };
        require!(ok, E::WrongTrack);
        let (ti, tj, _) = self.get_track(track).ok_or(E::WrongTrack)?;
        require!(ti == i && tj == j, E::NotCurrent);
        Ok(())
    }

    fn phase(&self, slot: u64) -> Phase {
        let o = self.open_at();
        if o == NONE { return Phase::Idle; }
        let (d, r) = (self.dcom(), self.drev());
        if slot <= o + d { Phase::Open } else if slot <= o + d + r { Phase::Reveal } else { Phase::Dead }
    }

    /// Deaths are applied lazily, exactly as in `programs/frccr` (`Vault::advance`).
    fn advance(&mut self, slot: u64) {
        if self.mode() == MODE_FROZEN || self.phase(slot) != Phase::Dead { return; }
        let a = self.attempts();
        let t = self.open_track();
        put_u64(self.d, O_OPEN, NONE);
        self.d[O_CLEN] = 0;
        if let Some(d) = guard::device_of(t) {
            // a device that runs out of attempts is ended; the account's own tracks are untouched
            if let Some((i, j, root)) = guard::View(self.g()).device(d) {
                if (j as u64) + 1 >= a { guard::end_device(self.gm(), d); } else { guard::set_device(self.gm(), d, i, j + 1, &root); }
            }
            return;
        }
        let o = Self::track_off(t) + 8;
        let (j, mode, clear) = m::die(self.mode(), t == fr::TRACK_RECOVERY, u32_at(self.d, o), a);
        put_u32(self.d, o, j);
        self.d[O_MODE] = mode;
        if clear && mode == MODE_RECOVERY { // the main track just ran out
            let r = O_REC + 8;
            let rj = m::enter_recovery(u32_at(self.d, r), a);
            put_u32(self.d, r, rj);
        }
        if clear { put_u64(self.d, O_CLAIM, 0); }
    }

    fn claim_at(&self) -> u64 { u64_at(self.d, O_CLAIM) }
    fn delay(&self) -> u64 {
        if cfg!(not(feature = "mainnet")) && self.d[O_PARAMS..O_PARAMS + 32] == LOCALNET_CLUSTER { LOCALNET_RECOVERY_DELAY_SLOTS } else { RECOVERY_DELAY_SLOTS }
    }

    /// The attempt's context, encoded once. The params hash is taken over the vault's stored bytes, which are
    /// `Params::encode` exactly.
    fn ctx(&self, track: u8, i: u64, j: u32) -> fr::flat::CtxBytes {
        let params_hash = fr::flat::params_hash(&self.d[O_PARAMS..O_PARAMS + PARAMS_LEN]);
        fr::flat::CtxBytes::new(&fr::Ctx { params_hash, cluster: arr(self.d, O_PARAMS), program: ID.to_bytes(),
                                           label: self.label(), epoch: self.epoch(), track, i, j })
    }

    fn session_key(&self) -> [u8; 32] { arr(self.d, O_SESSION) }
    fn session_expires(&self) -> u64 { u64_at(self.d, O_SESSION + 32) }
    fn session_cap(&self) -> u64 { u64_at(self.d, O_SESSION + 40) }
    fn session_spent(&self) -> u64 { u64_at(self.d, O_SESSION + 48) }
    fn session_scheme(&self) -> u8 { self.d[O_SESSION + 56] }
    fn session_seq(&self) -> u64 { u64_at(self.d, O_SESSION + 57) }
    fn set_session(&mut self, key: &[u8; 32], expires: u64, cap: u64, spent: u64, scheme: u8, seq: u64) {
        let o = O_SESSION;
        self.d[o..o + 32].copy_from_slice(key);
        put_u64(self.d, o + 32, expires);
        put_u64(self.d, o + 40, cap);
        put_u64(self.d, o + 48, spent);
        self.d[o + 56] = scheme;
        put_u64(self.d, o + 57, seq);
    }
    fn session(&self) -> m::Session {
        m::Session { scheme: self.session_scheme(), key_set: self.session_key() != [0; 32], expires: self.session_expires(),
                     cap: self.session_cap(), spent: self.session_spent(), seq: self.session_seq() }
    }
    fn end_session(&mut self) { let seq = self.session_seq(); self.set_session(&[0; 32], 0, 0, 0, 0, seq); }

    /// The state changes of an executed action, before anything it calls: sessions, guard settings, rotation.
    fn effects(&mut self, kind: &fr::Kind, track: u8, cell: u64) -> ProgramResult {
        fn each<'k>(k: &'k fr::Kind, f: &mut dyn FnMut(&'k fr::Kind) -> ProgramResult) -> ProgramResult {
            match k {
                fr::Kind::Batch(v) => { for x in v { each(x, f)?; } Ok(()) }
                fr::Kind::Solo(inner) | fr::Kind::Bound { inner, .. } => each(inner, f),
                k => f(k),
            }
        }
        let delay = self.delay();
        each(kind, &mut |k| {
            match k {
                fr::Kind::SessionGrant { key, expires_slot, cap } => {
                    require!(*key != [0; 32], E::BadAction);
                    let seq = self.session_seq();
                    self.set_session(key, *expires_slot, *cap, 0, SCHEME_ED25519, seq);
                }
                fr::Kind::SessionGrantFalcon { pk_hash, expires_slot, cap } => {
                    require!(*pk_hash != [0; 32], E::BadAction);
                    let seq = self.session_seq();
                    self.set_session(pk_hash, *expires_slot, *cap, 0, SCHEME_FALCON512, seq);
                }
                fr::Kind::SessionGrantWots { root, expires_slot, cap } => {
                    require!(*root != [0; 32], E::BadAction);
                    let seq = self.session_seq();
                    self.set_session(root, *expires_slot, *cap, 0, SCHEME_WOTS, seq);
                    guard::set_wots(self.gm(), seq, track, cell);
                }
                fr::Kind::SessionRevoke => self.end_session(),
                // an heir waits at least as long as a recovery claim
                fr::Kind::SetHeir { wait, .. } => require!(*wait >= delay, E::BadAction),
                _ => {}
            }
            Ok(())
        })?;
        guard::apply(self.gm(), kind).map_err(gerr)?;
        if let fr::Kind::Rotate { main_root, rec_root } = strip(kind) {
            self.set_track(fr::TRACK_MAIN, 0, 0, main_root);
            self.set_track(fr::TRACK_RECOVERY, 0, 0, rec_root);
            let e = self.epoch() + 1;
            put_u32(self.d, O_EPOCH, e);
            self.d[O_MODE] = MODE_MAIN;
            put_u64(self.d, O_CLAIM, 0);
            self.end_session();
            guard::on_rotate(self.gm(), track == fr::TRACK_RECOVERY);
        }
        Ok(())
    }
}

/// The action under its wrappers: a Bound's inner action, then a Solo's.
fn strip(k: &fr::Kind) -> &fr::Kind {
    let k = if let fr::Kind::Bound { inner, .. } = k { inner } else { k };
    if let fr::Kind::Solo(inner) = k { inner } else { k }
}

/// An Anchor event from its discriminator and Borsh fields.
fn emit(parts: &[&[u8]]) {
    let mut b: Vec<u8> = Vec::with_capacity(128);
    for p in parts { b.extend_from_slice(p); }
    #[cfg(target_os = "solana")]
    // SAFETY: the syscall reads one slice descriptor from `ps`, which outlives the call.
    // nosemgrep: unsafe-usage
    unsafe {
        let ps: [&[u8]; 1] = [&b];
        pinocchio::syscalls::sol_log_data(ps.as_ptr() as *const u8, 1);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = b;
}

/// Anchor's `Account<Vault>` checks, minus the PDA re-derivation (see the crate documentation).
fn vault_checks(a: &AccountView) -> ProgramResult {
    require!(a.owned_by(&ID), E::AccountOwnedByWrongProgram);
    require!(a.is_writable(), E::ConstraintMut);
    let d = a.try_borrow()?;
    require!(d.len() >= 8, E::AccountDiscriminatorNotFound);
    require!(d[..8] == DISC_VAULT, E::AccountDiscriminatorMismatch);
    require!(d.len() >= SPACE, E::AccountDidNotDeserialize); // a vault from before sessions: `migrate` grows it
    Ok(())
}

fn slot() -> Result<u64, ProgramError> { Ok(Clock::get()?.slot) }

/// Move lamports out of the program-owned account, keeping it rent-exempt.
fn pay(src: &AccountView, dst: &AccountView, lamports: u64) -> ProgramResult {
    require!(dst.is_writable(), E::AccountsMismatch);
    let keep = Rent::get()?.try_minimum_balance(src.data_len())?;
    require!(src.lamports().saturating_sub(lamports) >= keep, E::Insufficient);
    src.set_lamports(src.lamports() - lamports);
    dst.set_lamports(dst.lamports().checked_add(lamports).ok_or(ProgramError::ArithmeticOverflow)?);
    Ok(())
}

/// `root_slot` of a vote account, as in `programs/frccr` (`vote_root`).
fn vote_root(d: &[u8]) -> Option<u64> {
    let u32_at = |p: usize| d.get(p..p + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()));
    let u64_at = |p: usize| d.get(p..p + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap()));
    let (mut p, vote_len) = match u32_at(0)? {
        1 => (4 + 32 + 32 + 1, 12usize),
        2 => (4 + 32 + 32 + 1, 13usize),
        3 => {
            let mut p = 4 + 32 * 4 + 2 + 2 + 8;
            p += if *d.get(p)? == 1 { 1 + 48 } else { 1 };
            (p, 13usize)
        }
        _ => return None,
    };
    let n = u64_at(p)? as usize;
    if n > 64 { return None; }
    p += 8 + n * vote_len;
    match *d.get(p)? { 1 => u64_at(p + 1), _ => None }
}

/// Anchor's `emit!`: one `sol_log_data` record, the event discriminator then the Borsh fields.
/// An Anchor event: discriminator, then the label and the u64 fields, Borsh.
fn emit_claim_event(disc: &[u8; 8], label: &[u8; 32], slot: u64, due: Option<u64>) {
    let mut b = [0u8; 8 + 32 + 8 + 8];
    b[..8].copy_from_slice(disc);
    b[8..40].copy_from_slice(label);
    b[40..48].copy_from_slice(&slot.to_le_bytes());
    let n = match due { Some(d) => { b[48..56].copy_from_slice(&d.to_le_bytes()); 56 } None => 48 };
    #[cfg(target_os = "solana")]
    // SAFETY: the syscall reads one slice descriptor from `parts`, which outlives the call.
    // nosemgrep: unsafe-usage
    unsafe {
        let parts: [&[u8]; 1] = [&b[..n]];
        pinocchio::syscalls::sol_log_data(parts.as_ptr() as *const u8, 1);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = (b, n);
}

fn emit_authorized(label: &[u8; 32], epoch: u32, track: u8, i: u64, j: u32, digest: &[u8; 48]) {
    let mut b = [0u8; 8 + 32 + 4 + 1 + 8 + 4 + 48];
    b[..8].copy_from_slice(&DISC_AUTHORIZED);
    b[8..40].copy_from_slice(label);
    b[40..44].copy_from_slice(&epoch.to_le_bytes());
    b[44] = track;
    b[45..53].copy_from_slice(&i.to_le_bytes());
    b[53..57].copy_from_slice(&j.to_le_bytes());
    b[57..105].copy_from_slice(digest);
    #[cfg(target_os = "solana")]
    // SAFETY: the syscall reads one slice descriptor from `parts`, which outlives the call.
    // nosemgrep: unsafe-usage
    unsafe {
        let parts: [&[u8]; 1] = [&b];
        pinocchio::syscalls::sol_log_data(parts.as_ptr() as *const u8, 1);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = b;
}

// ---------------------------------------------------------------- instructions

pub fn process(_program_id: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    require!(data.len() >= 8, E::InstructionFallbackNotFound);
    let (tag, rest) = data.split_at(8);
    let mut r = Rd { d: rest, p: 0 };
    match <[u8; 8]>::try_from(tag).unwrap() {
        IX_COMMIT => commit(accounts, &mut r),
        IX_REVEAL => reveal(accounts, &mut r),
        IX_REGISTER => register(accounts, &mut r),
        IX_POKE => poke(accounts),
        IX_SESSION => session_transfer(accounts, &mut r),
        IX_SESSION_FALCON => session_transfer_falcon(accounts, &mut r),
        IX_MIGRATE => migrate(accounts),
        IX_RECOVERY_CLAIM => recovery_claim(accounts, &mut r),
        IX_RECOVERY_FINISH => recovery_finish(accounts),
        IX_EXECUTE_HELD => execute_held(accounts, &mut r),
        IX_VETO => veto(accounts, &mut r),
        IX_VETO_CHAIN => veto_chain(accounts, &mut r),
        IX_HEIR_CLAIM => heir_claim(accounts, &mut r),
        IX_HEIR_FINISH => heir_finish(accounts),
        IX_SESSION_WOTS => session_transfer_wots(accounts, &mut r),
        _ => Err(E::InstructionFallbackNotFound.into()),
    }
}

fn register(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, payer, system, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let label: [u8; 32] = r.a()?;
    let params_bytes = r.take(PARAMS_LEN)?;
    let main_root: [u8; 48] = r.a()?;
    let rec_root: [u8; 48] = r.a()?;
    require!(payer.is_signer(), E::AccountNotSigner);
    require!(system.address() == &SYSTEM, E::InvalidProgramId);
    let p = fr::Params { cluster: arr(params_bytes, 0), a_log2: params_bytes[32], m: params_bytes[33], dcom: u32_at(params_bytes, 34),
                         drev: u32_at(params_bytes, 38), d0: u64_at(params_bytes, 42), g: u32_at(params_bytes, 50), cap: params_bytes[54] };
    // a mainnet build takes mainnet accounts only: a test tag there would carry the 30-slot recovery wait
    #[cfg(feature = "mainnet")]
    require!(p.cluster == MAINNET_CLUSTER, E::BadParams);
    let (pda, bump) = Address::find_program_address(&[SEED, &label], &ID);
    require!(vault.address() == &pda, E::ConstraintSeeds);
    // Anchor's `init`: create the account, or top up, allocate and assign one that already holds lamports.
    let rent = Rent::get()?.try_minimum_balance(SPACE)?;
    let bump_b = [bump];
    let seeds = [Seed::from(SEED), Seed::from(&label), Seed::from(&bump_b)];
    let signer = [Signer::from(&seeds)];
    if vault.lamports() == 0 {
        pinocchio_system::instructions::CreateAccount { from: payer, to: vault, lamports: rent, space: SPACE as u64, owner: &ID }
            .invoke_signed(&signer)?;
    } else {
        let need = rent.saturating_sub(vault.lamports());
        if need > 0 { pinocchio_system::instructions::Transfer { from: payer, to: vault, lamports: need }.invoke()?; }
        pinocchio_system::instructions::Allocate { account: vault, space: SPACE as u64 }.invoke_signed(&signer)?;
        pinocchio_system::instructions::Assign { account: vault, owner: &ID }.invoke_signed(&signer)?;
    }
    require!(p.validate(), E::BadParams);
    let mut d = vault.try_borrow_mut()?;
    d[..8].copy_from_slice(&DISC_VAULT);
    d[O_LABEL..O_LABEL + 32].copy_from_slice(&label);
    d[O_BUMP] = bump;
    d[O_PARAMS..O_PARAMS + PARAMS_LEN].copy_from_slice(params_bytes);
    let mut v = Vault { d: &mut d };
    put_u32(v.d, O_EPOCH, 0);
    v.d[O_MODE] = MODE_MAIN;
    v.set_track(fr::TRACK_MAIN, 0, 0, &main_root);
    v.set_track(fr::TRACK_RECOVERY, 0, 0, &rec_root);
    put_u64(v.d, O_OPEN, NONE);
    // c_len, c, recent, recent_pos and the session are zero in a new account
    Ok(())
}

fn commit(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, payer, system, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let track = r.u8()?;
    let i = r.u64()?;
    let j = r.u32()?;
    let digest: [u8; 48] = r.a()?;
    vault_checks(vault)?;
    require!(payer.is_signer(), E::AccountNotSigner);
    require!(payer.is_writable(), E::ConstraintMut);
    require!(system.address() == &SYSTEM, E::InvalidProgramId);
    let s = slot()?;
    let deposit = {
        let mut d = vault.try_borrow_mut()?;
        let mut v = Vault { d: &mut d };
        v.advance(s);
        v.require_current(track, i, j)?;
        match v.phase(s) {
            Phase::Idle => { put_u64(v.d, O_OPEN, s); guard::set_open_track(v.gm(), track); }
            Phase::Open => require!(v.open_track() == track, E::WrongTrack),
            _ => return Err(E::WindowClosed.into()),
        }
        let n = v.c_len();
        require!(!(0..n).any(|k| v.c(k) == digest), E::Duplicate);
        require!(n < v.d[O_PARAMS + 33] as usize, E::WindowFull);
        v.d[O_C + 48 * n..O_C + 48 * (n + 1)].copy_from_slice(&digest);
        v.d[O_CLEN] = n as u8 + 1;
        // the opening commitment pays M deposits (see the Anchor build's commit)
        let d = v.deposit(j);
        if n == 0 { d.saturating_mul(v.d[O_PARAMS + 33] as u64) } else { d }
    };
    pinocchio_system::instructions::Transfer { from: payer, to: vault, lamports: deposit }.invoke()
}

fn reveal(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    trace!("start");
    let [vault, rest @ ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let track = r.u8()?;
    let i = r.u64()?;
    let j = r.u32()?;
    let secret: [u8; 48] = r.a()?;
    let head: [u8; 48] = r.a()?;
    let n_path = r.u32()? as usize;
    let path_bytes = r.take(n_path.checked_mul(48).ok_or(E::InstructionDidNotDeserialize)?)?;
    // SAFETY: [u8; 48] has alignment 1 and the slice holds exactly n_path of them.
    // nosemgrep: unsafe-usage
    let path: &[[u8; 48]] = unsafe { core::slice::from_raw_parts(path_bytes.as_ptr() as *const [u8; 48], n_path) };
    let n_action = r.u32()? as usize;
    let action = r.take(n_action)?;
    let nv = r.u8()? as usize;
    trace!("parsed");
    vault_checks(vault)?;
    trace!("vault checked");
    let s = slot()?;
    require!(rest.len() >= nv, E::AccountsMismatch);
    let (votes, rem) = rest.split_at(nv);

    let (label, bump, kind, cleared) = {
        let mut d = vault.try_borrow_mut()?;
        let mut v = Vault { d: &mut d };
        v.advance(s);
        v.require_current(track, i, j)?;
        require!(v.phase(s) == Phase::Reveal, E::NotRevealPhase);
        require!(v.open_track() == track, E::WrongTrack);
        // finality guard: the close of this attempt must be provably final, or long past
        // (docs/QUANTUM-STRICT.md): vote accounts, Afterglow's checkpoint and the epoch-stakes table may witness
        let close = v.open_at() + v.dcom();
        let strict = v.strict();
        let fallback = if strict { v.drev() / 2 } else { FALLBACK_SLOTS.min(v.drev() / 2) };
        if s < close.saturating_add(fallback) {
            let mut datas = Vec::with_capacity(votes.len());
            for a in votes { datas.push(a.try_borrow()?); }
            let keys: Vec<[u8; 32]> = votes.iter().map(|a| a.address().to_bytes()).collect();
            let mut ws = Vec::with_capacity(votes.len());
            for ((a, d), k) in votes.iter().zip(&datas).zip(&keys) {
                // SAFETY: the owner is read between instructions, with no outside call in flight
                let owner = unsafe { a.owner() }.to_bytes();
                ws.push(if owner == VOTE_PROGRAM.to_bytes() { fr::finality::Witness::Vote { key: k, root: vote_root(d) } }
                    else if *k == fr::afterglow::LATEST && owner == fr::afterglow::PROGRAM {
                        fr::finality::Witness::Checkpoint(fr::afterglow::latest_slot_here(k, &owner, d)) }
                    else if *k == fr::finality::STAKES_CURRENT && owner == fr::finality::STAKES_PROGRAM { fr::finality::Witness::Stakes(d) }
                    else { return Err(E::NotAVoteAccount.into()) });
            }
            require!(fr::finality::proven(close, Clock::get()?.epoch, strict, &ws), E::FinalityNotProven);
        }
        trace!("finality guard");
        require!(v.path_len(j) == Some(path.len()), E::BadPath);
        let cx = v.ctx(track, i, j);
        let (_, _, root) = v.get_track(track).ok_or(E::WrongTrack)?;
        trace!("params hash + ctx");
        // 1. the credential: H0(ctx, s) = head, and head sits at index j under this cell's root
        require!(fr::flat::head(&cx, &secret) == head, E::BadCredential);
        trace!("head");
        require!(v.proved_root(&cx, &head, path).is_some_and(|r| r == root), E::BadCredential);
        trace!("merkle path");
        // 2. an eligible digest opens to exactly this action
        let c = fr::flat::commitment(&cx, action, &secret);
        require!((0..v.c_len()).any(|k| v.c(k) == c), E::NotCommitted);
        trace!("commitment");
        // 3. the action is canonical for this account, cell and track
        let a = fr::Action::decode(action).map_err(|_| ProgramError::from(E::BadAction))?;
        trace!("action decode");
        let label = v.label();
        require!(a.cluster[..] == v.d[O_PARAMS..O_PARAMS + 32] && a.program == ID.to_bytes() && a.label == label
            && a.epoch == v.epoch() && a.track == track && a.i == i, E::BadAction);
        let recent = &v.d[O_RECENT..O_RPOS];
        require!(a.request_id == [0; 16] || !recent.chunks_exact(16).any(|x| x == a.request_id), E::DuplicateRequest);
        if track == fr::TRACK_RECOVERY { require!(matches!(strip(&a.kind), fr::Kind::Rotate { .. }), E::RecoveryOnlyRotates); }
        // 4. the guard: inside the policy it executes now, outside it is held
        // a bound call whose accounts the guard can follow runs inside the policy, checked after it ran (GUARD.md 8)
        let cleared = clearance(v.g(), vault, &a.kind, rem);
        let verdict = guard::classify_with(guard::View(v.g()), &a.kind, track == fr::TRACK_RECOVERY, s, &vault.address().to_bytes(),
                                           cleared.as_ref().map(|c| c.native));
        let cleared = if matches!(verdict, guard::Verdict::Execute { .. }) && guard::View(v.g()).active() { cleared } else { None };
        if verdict == guard::Verdict::Hold { let e = v.epoch(); guard::hold(v.gm(), action, s, e).map_err(gerr)?; }
        let digest = fr::flat::h(b"frccr.v2.receipt\0", &[action]);
        trace!("checks + receipt hash");
        emit_authorized(&label, v.epoch(), track, i, j, &digest);
        trace!("event");
        // an action the everyday key reveals cancels a pending recovery claim (unless locked) and any heir claim
        if track != fr::TRACK_RECOVERY {
            if v.claim_at() != 0 && !guard::View(v.g()).locked() {
                put_u64(v.d, O_CLAIM, 0);
                emit_claim_event(&DISC_CANCELLED, &label, s, None);
            }
            if guard::owner_acted(v.gm()) { emit(&[&DISC_HEIR_CANCELLED, &label, &s.to_le_bytes()]); }
        }
        // effects first: consume the cell before any outside call
        v.set_track(track, i + 1, 0, &a.next_root);
        put_u64(v.d, O_OPEN, NONE);
        v.d[O_CLEN] = 0;
        if a.request_id != [0; 16] {
            let pos = v.d[O_RPOS] as usize;
            v.d[O_RECENT + 16 * pos..O_RECENT + 16 * (pos + 1)].copy_from_slice(&a.request_id);
            v.d[O_RPOS] = ((pos + 1) % RECENT) as u8;
        }
        match verdict {
            guard::Verdict::Execute { out } => {
                if guard::View(v.g()).active() { guard::charge(v.gm(), s, out); }
                v.effects(&a.kind, track, i)?;
            }
            guard::Verdict::Hold => {
                let (hd, mature, _) = guard::View(v.g()).held().ok_or(E::NotHeld)?;
                emit(&[&DISC_HELD, &label, &hd, &mature.to_le_bytes()]);
                return Ok(());
            }
        }
        (label, v.bump(), a.kind, cleared)
    }; // the vault's data is released here, before any outside call
    trace!("effects");
    execute(vault, &label, bump, kind, rem, cleared.as_ref())?;
    trace!("payout");
    Ok(())
}

/// The balance an expectation watches: lamports, or the amount of an SPL token account (Token or Token-2022 owned).
fn balance(what: u8, a: &AccountView) -> Result<i128, ProgramError> {
    if what == fr::EXPECT_LAMPORTS { return Ok(a.lamports() as i128); }
    require!(a.owned_by(&Address::new_from_array(TOKEN_PROGRAM)) || a.owned_by(&Address::new_from_array(TOKEN_2022_PROGRAM)), E::AccountsMismatch);
    let d = a.try_borrow()?;
    require!(d.len() >= 72, E::AccountsMismatch);
    Ok(u64_at(&d, 64) as i128)
}

type Head = ([u8; 32], [u8; 32], bool, bool, u64);

/// The accounts a bound action's calls are passed, as the guard reads them (the vault left out: its data is ours and
/// borrowed). None when some account is missing, which `execute` refuses anyway.
fn seen_of<'a>(vault: &AccountView, kind: &fr::Kind, rem: &'a [AccountView]) -> Option<(Vec<Head>, Vec<pinocchio::account::Ref<'a, [u8]>>)> {
    let mut head = Vec::new();
    let mut data = Vec::new();
    for (key, writable) in guard::call_accounts(kind) {
        if key == vault.address().to_bytes() { continue; }
        let a = rem.iter().find(|a| a.address().to_bytes() == key)?;
        // SAFETY: the owner is read between instructions, with no outside call in flight
        let owner = unsafe { a.owner() }.to_bytes();
        head.push((key, owner, writable, a.executable(), a.lamports()));
        data.push(a.try_borrow().ok()?);
    }
    Some((head, data))
}

fn seen<'a>(head: &[Head], data: &'a [pinocchio::account::Ref<'a, [u8]>]) -> Vec<guard::Seen<'a>> {
    head.iter().zip(data).map(|(&(key, owner, writable, exec, lamports), d)| guard::Seen { key, owner, writable, exec, lamports, data: &d[..] }).collect()
}

/// Clear a bound call's accounts for the precise rule (`guard::snapshot`), or None (the call is held).
fn clearance(g: &[u8], vault: &AccountView, kind: &fr::Kind, rem: &[AccountView]) -> Option<guard::Cleared> {
    let fr::Kind::Bound { expect, .. } = kind else { return None };
    let (head, data) = seen_of(vault, kind, rem)?;
    guard::snapshot(guard::View(g), &vault.address().to_bytes(), &ID.to_bytes(), expect, &seen(&head, &data), &guard::call_programs(kind))
}

/// Run an authorized action. Remaining accounts: the action's own, one per expectation of a Bound, then the
/// instructions sysvar for a Solo (as `programs/frccr` `execute`). `cleared`: what the precise rule checks after.
fn execute(vault: &AccountView, label: &[u8; 32], bump: u8, kind: fr::Kind, rem: &[AccountView], cleared: Option<&guard::Cleared>) -> ProgramResult {
    let whole = if cleared.is_some() { Some(kind.clone()) } else { None };
    let (expect, kind) = match kind { fr::Kind::Bound { expect, inner } => (expect, *inner), k => (Vec::new(), k) };
    let (solo, kind) = match kind { fr::Kind::Solo(inner) => (true, *inner), k => (false, k) };
    let rem = if solo {
        let (sys, r) = rem.split_last().ok_or(E::NotAlone)?;
        require!(sys.address().as_array() == &fr::INSTRUCTIONS_SYSVAR && fr::solo_ok(&sys.try_borrow()?, &ID.to_bytes()), E::NotAlone);
        r
    } else { rem };
    require!(rem.len() >= expect.len(), E::AccountsMismatch);
    let (rem, watch) = rem.split_at(rem.len() - expect.len());
    let mut before = Vec::with_capacity(expect.len());
    for (e, a) in expect.iter().zip(watch) {
        require!(a.address().to_bytes() == e.account, E::AccountsMismatch);
        before.push(balance(e.what, a)?);
    }
    let items: &[fr::Kind] = match &kind { fr::Kind::Batch(b) => b, k => core::slice::from_ref(k) };
    let mut off = 0usize;
    for k in items {
        match k {
            fr::Kind::Transfer { to, lamports } => {
                let dst = rem.get(off).ok_or(E::AccountsMismatch)?;
                require!(dst.address().to_bytes() == *to, E::AccountsMismatch);
                pay(vault, dst, *lamports)?;
                off += 1;
            }
            fr::Kind::Tip { lamports } => {
                let dst = rem.get(off).ok_or(E::AccountsMismatch)?;
                pay(vault, dst, *lamports)?;
                off += 1;
            }
            fr::Kind::Invoke { program, metas, data } => {
                require!(*program != ID.to_bytes(), E::NoReentry);
                let n = metas.len() + 1;
                require!(rem.len() >= off + n, E::AccountsMismatch);
                let sl = &rem[off..off + n];
                require!(sl[0].address().to_bytes() == *program && sl[0].executable(), E::AccountsMismatch);
                let mut ams = Vec::with_capacity(metas.len());
                let mut views = Vec::with_capacity(metas.len());
                for (q, m) in metas.iter().enumerate() {
                    let acc = &sl[q + 1];
                    require!(acc.address().to_bytes() == m.pubkey, E::AccountsMismatch);
                    // the account's PDA is the only signer FR-CCR provides
                    require!(!m.is_signer || acc.address() == vault.address(), E::AccountsMismatch);
                    ams.push(InstructionAccount::new(acc.address(), m.is_writable, m.is_signer));
                    views.push(acc);
                }
                let ix = InstructionView { program_id: sl[0].address(), data, accounts: &ams };
                let bump_b = [bump];
                let seeds = [Seed::from(SEED), Seed::from(label), Seed::from(&bump_b)];
                invoke_signed_with_slice(&ix, &views, &[Signer::from(&seeds)])?;
                off += n;
            }
            fr::Kind::Batch(_) | fr::Kind::Solo(_) | fr::Kind::Bound { .. } => return Err(E::BadAction.into()),
            _ => {}
        }
    }
    require!(off == rem.len(), E::AccountsMismatch);
    for ((e, a), b) in expect.iter().zip(watch).zip(before) {
        let d = balance(e.what, a)? - b;
        require!(d >= e.min as i128 && d <= e.max as i128, E::OutcomeOutOfBounds);
    }
    if let (Some(c), Some(whole)) = (cleared, whole) {
        let (head, data) = seen_of(vault, &whole, rem).ok_or(E::CallBrokeRule)?;
        require!(guard::after(c, &vault.address().to_bytes(), &seen(&head, &data)), E::CallBrokeRule);
    }
    Ok(())
}

/// As `programs/frccr` `execute_held`: permissionless once the hold is over and nobody vetoed.
fn execute_held(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, rem @ ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let n = r.u32()? as usize;
    let action = r.take(n)?;
    vault_checks(vault)?;
    let s = slot()?;
    let (label, bump, kind) = {
        let mut d = vault.try_borrow_mut()?;
        let mut v = Vault { d: &mut d };
        v.advance(s);
        require!(v.mode() == MODE_MAIN, E::WrongTrack);
        let e = v.epoch();
        guard::release(v.gm(), action, s, e).map_err(gerr)?;
        let a = fr::Action::decode(action).map_err(|_| ProgramError::from(E::BadAction))?;
        let label = v.label();
        require!(a.cluster[..] == v.d[O_PARAMS..O_PARAMS + 32] && a.program == ID.to_bytes() && a.label == label && a.epoch == e, E::BadAction);
        let out = guard::outflow(guard::View(v.g()), &a.kind, &vault.address().to_bytes());
        if guard::View(v.g()).active() { guard::charge(v.gm(), s, out); }
        v.effects(&a.kind, a.track, a.i)?;
        emit(&[&DISC_HELD_EXECUTED, &label, &guard::held_digest(action)]);
        (label, v.bump(), a.kind)
    };
    execute(vault, &label, bump, kind, rem, None)
}

/// As `programs/frccr` `veto`: the recovery key's bare veto (main and device keys reveal `Kind::Veto` instead).
fn veto(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let track = r.u8()?;
    let i = r.u64()?;
    let j = r.u32()?;
    let secret: [u8; 48] = r.a()?;
    let head: [u8; 48] = r.a()?;
    let n_path = r.u32()? as usize;
    let path_bytes = r.take(n_path.checked_mul(48).ok_or(E::InstructionDidNotDeserialize)?)?;
    // SAFETY: [u8; 48] has alignment 1 and the slice holds exactly n_path of them.
    // nosemgrep: unsafe-usage
    let path: &[[u8; 48]] = unsafe { core::slice::from_raw_parts(path_bytes.as_ptr() as *const [u8; 48], n_path) };
    vault_checks(vault)?;
    let s = slot()?;
    let mut d = vault.try_borrow_mut()?;
    let mut v = Vault { d: &mut d };
    v.advance(s);
    require!(v.mode() == MODE_MAIN, E::WrongTrack);
    require!(track == fr::TRACK_RECOVERY, E::WrongTrack); // main and device keys veto with Kind::Veto
    require!(v.claim_at() == 0, E::ClaimPending); // veto first, then claim
    let (ti, tj, root) = v.get_track(track).ok_or(E::WrongTrack)?;
    require!(ti == i && tj == j, E::NotCurrent);
    require!(m::bare_spare(j, v.attempts()), E::NoAttemptToSpare); // room for the skip and a rotation
    require!(v.path_len(j) == Some(path.len()), E::BadPath);
    let cx = v.ctx(track, i, j);
    require!(fr::flat::head(&cx, &secret) == head, E::BadCredential);
    require!(v.proved_root(&cx, &head, path).is_some_and(|x| x == root), E::BadCredential);
    v.set_track(track, i, j + 1, &root);
    if v.open_at() != NONE && v.open_track() == track { put_u64(v.d, O_OPEN, NONE); v.d[O_CLEN] = 0; }
    guard::veto(v.gm(), guard::Vetoer::Recovery, None).map_err(gerr)?;
    emit(&[&DISC_VETOED, &v.label(), &[track], &s.to_le_bytes()]);
    Ok(())
}

/// As `programs/frccr` `veto_chain`: a guardian (who 0 or 1, paying the veto deposit) or the duress code (2).
fn veto_chain(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, payer, system, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let who = r.u8()?;
    let x: [u8; 48] = r.a()?;
    vault_checks(vault)?;
    require!(payer.is_signer(), E::AccountNotSigner);
    require!(system.address() == &SYSTEM, E::InvalidProgramId);
    let s = slot()?;
    let deposit = {
        let mut d = vault.try_borrow_mut()?;
        let mut v = Vault { d: &mut d };
        v.advance(s);
        require!(v.mode() == MODE_MAIN, E::WrongTrack);
        let w = match who { 0 | 1 => guard::Vetoer::Guardian(who as usize), 2 => guard::Vetoer::Duress, _ => return Err(E::BadChain.into()) };
        let dep = guard::veto(v.gm(), w, Some(&x)).map_err(gerr)?;
        emit(&[&DISC_VETOED, &v.label(), &[16 + who], &s.to_le_bytes()]);
        dep
    };
    if deposit > 0 { pinocchio_system::instructions::Transfer { from: payer, to: vault, lamports: deposit }.invoke()?; }
    Ok(())
}

fn heir_claim(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let x: [u8; 48] = r.a()?;
    vault_checks(vault)?;
    let s = slot()?;
    let mut d = vault.try_borrow_mut()?;
    let mut v = Vault { d: &mut d };
    v.advance(s);
    require!(v.mode() == MODE_MAIN, E::WrongTrack);
    require!(!guard::View(v.g()).locked(), E::Locked);
    let due = guard::heir_claim(v.gm(), &x, s).map_err(gerr)?;
    emit(&[&DISC_HEIR_CLAIMED, &v.label(), &s.to_le_bytes(), &due.to_le_bytes()]);
    Ok(())
}

fn heir_finish(accounts: &[AccountView]) -> ProgramResult {
    let [vault, heir, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    vault_checks(vault)?;
    let s = slot()?;
    let label = {
        let mut d = vault.try_borrow_mut()?;
        let mut v = Vault { d: &mut d };
        v.advance(s);
        require!(v.mode() == MODE_MAIN, E::WrongTrack);
        require!(!guard::View(v.g()).locked(), E::Locked);
        let to = guard::heir_due(v.g(), s).map_err(gerr)?;
        require!(heir.address().to_bytes() == to, E::AccountsMismatch);
        v.d[O_MODE] = MODE_FROZEN;
        put_u64(v.d, O_OPEN, NONE);
        v.d[O_CLEN] = 0;
        v.end_session();
        v.label()
    };
    let amount = vault.lamports().saturating_sub(Rent::get()?.try_minimum_balance(vault.data_len())?);
    pay(vault, heir, amount)?;
    emit(&[&DISC_HEIR_PAID, &label, &heir.address().to_bytes(), &amount.to_le_bytes()]);
    Ok(())
}

/// As `programs/frccr` `session_transfer_wots`: hash-only quick pay with a Winternitz one-time signature.
fn session_transfer_wots(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, to, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let lamports = r.u64()?;
    let seq = r.u64()?;
    let n_sig = r.u32()? as usize;
    let sig = r.take(n_sig)?;
    let n_path = r.u32()? as usize;
    let path = r.take(n_path)?;
    vault_checks(vault)?;
    require!(to.is_writable(), E::ConstraintMut);
    let s = slot()?;
    {
        let mut d = vault.try_borrow_mut()?;
        let v = Vault { d: &mut d };
        require!(v.mode() != MODE_FROZEN, E::Frozen);
        require!(!guard::View(v.g()).locked(), E::Locked);
        let key = v.session_key();
        require!(v.session_scheme() == SCHEME_WOTS && key != [0; 32], E::NoSession);
        let (spent, next) = m::spend(v.mode(), &v.session(), SCHEME_WOTS, s, lamports, Some(seq)).map_err(merr)?;
        let leaf = seq.checked_sub(guard::View(v.g()).wots_base()).filter(|l| *l < 1 << guard::WOTS_HEIGHT).ok_or(E::SessionCap)?;
        let m = guard::wots_msg(&ID.to_bytes(), &v.label(), v.epoch(), seq, &to.address().to_bytes(), lamports);
        require!(guard::wots_verify(&key, &v.label(), v.epoch(), leaf as u32, &m, sig, path), E::BadSessionSignature);
        put_u64(v.d, O_SESSION + 48, spent);
        put_u64(v.d, O_SESSION + 57, next);
    }
    pay(vault, to, lamports)
}

fn session_transfer(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, session, to, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let lamports = r.u64()?;
    vault_checks(vault)?;
    require!(session.is_signer(), E::AccountNotSigner);
    require!(to.is_writable(), E::ConstraintMut);
    let s = slot()?;
    {
        let mut d = vault.try_borrow_mut()?;
        let v = Vault { d: &mut d };
        require!(v.mode() != MODE_FROZEN, E::Frozen);
        require!(!guard::View(v.g()).locked(), E::Locked);
        require!(v.session_scheme() == SCHEME_ED25519, E::NoSession);
        let key = v.session_key();
        require!(key != [0; 32] && key == session.address().to_bytes(), E::NoSession);
        let (spent, _) = m::spend(v.mode(), &v.session(), SCHEME_ED25519, s, lamports, None).map_err(merr)?;
        put_u64(v.d, O_SESSION + 48, spent);
    }
    pay(vault, to, lamports)
}

fn session_transfer_falcon(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, to, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let lamports = r.u64()?;
    let seq = r.u64()?;
    let n_key = r.u32()? as usize;
    let prepared = r.take(n_key)?;
    let n_sig = r.u32()? as usize;
    let sig = r.take(n_sig)?;
    vault_checks(vault)?;
    require!(to.is_writable(), E::ConstraintMut);
    let s = slot()?;
    {
        let mut d = vault.try_borrow_mut()?;
        let v = Vault { d: &mut d };
        require!(v.mode() != MODE_FROZEN, E::Frozen);
        require!(!guard::View(v.g()).locked(), E::Locked);
        let key = v.session_key();
        require!(v.session_scheme() == SCHEME_FALCON512 && key != [0; 32], E::NoSession);
        require!(prepared.len() == fr::FALCON512_PREPARED_LEN && fr::falcon_key_hash(prepared) == key, E::NoSession);
        let (spent, next) = m::spend(v.mode(), &v.session(), SCHEME_FALCON512, s, lamports, Some(seq)).map_err(merr)?;
        let msg = fr::falcon_session_msg(&ID.to_bytes(), &v.label(), v.epoch(), seq, &to.address().to_bytes(), lamports);
        trace!("falcon: checks done");
        let Some(k) = frccr_fnvrfy::Prepared::from_bytes(prepared) else { return Err(E::NoSession.into()) };
        let ok = frccr_fnvrfy::verify_probed(&k, sig, &msg, |_s| { trace!(_s); });
        trace!("falcon: verified");
        require!(ok, E::BadSessionSignature);
        put_u64(v.d, O_SESSION + 48, spent);
        put_u64(v.d, O_SESSION + 57, next);
    }
    pay(vault, to, lamports)
}

fn migrate(accounts: &[AccountView]) -> ProgramResult {
    let [vault, payer, system, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    require!(vault.owned_by(&ID), E::AccountsMismatch);
    require!(vault.is_writable(), E::ConstraintMut);
    require!(payer.is_signer(), E::AccountNotSigner);
    require!(system.address() == &SYSTEM, E::InvalidProgramId);
    {
        let d = vault.try_borrow()?;
        require!(d.len() >= 8 && d[..8] == DISC_VAULT, E::AccountsMismatch);
        if d.len() >= SPACE { return Ok(()); }
    }
    let need = Rent::get()?.try_minimum_balance(SPACE)?.saturating_sub(vault.lamports());
    if need > 0 { pinocchio_system::instructions::Transfer { from: payer, to: vault, lamports: need }.invoke()?; }
    vault.resize(SPACE)
}

/// As `programs/frccr` `recovery_claim`: the recovery key reveals its current credential with no commitment, which
/// retires that attempt and starts the wait.
fn recovery_claim(accounts: &[AccountView], r: &mut Rd) -> ProgramResult {
    let [vault, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    let i = r.u64()?;
    let j = r.u32()?;
    let secret: [u8; 48] = r.a()?;
    let head: [u8; 48] = r.a()?;
    let n_path = r.u32()? as usize;
    let path_bytes = r.take(n_path.checked_mul(48).ok_or(E::InstructionDidNotDeserialize)?)?;
    // SAFETY: [u8; 48] has alignment 1 and the slice holds exactly n_path of them.
    // nosemgrep: unsafe-usage
    let path: &[[u8; 48]] = unsafe { core::slice::from_raw_parts(path_bytes.as_ptr() as *const [u8; 48], n_path) };
    vault_checks(vault)?;
    let s = slot()?;
    let mut d = vault.try_borrow_mut()?;
    let mut v = Vault { d: &mut d };
    v.advance(s);
    require!(v.mode() == MODE_MAIN, E::WrongTrack);
    require!(v.claim_at() == 0, E::ClaimPending);
    let t = fr::TRACK_RECOVERY;
    require!(v.t_i(t) == i && v.t_j(t) == j, E::NotCurrent);
    m::may_claim(v.mode(), v.claim_at(), j, v.attempts()).map_err(merr)?;
    require!(v.path_len(j) == Some(path.len()), E::BadPath);
    let cx = v.ctx(t, i, j);
    require!(fr::flat::head(&cx, &secret) == head, E::BadCredential);
    require!(v.proved_root(&cx, &head, path).is_some_and(|r| r[..] == *v.t_root(t)), E::BadCredential);
    put_u32(v.d, Vault::track_off(t) + 8, j + 1);
    let at = m::claim_slot(s);
    put_u64(v.d, O_CLAIM, at);
    let due = at.saturating_add(v.delay());
    emit_claim_event(&DISC_CLAIMED, &v.label(), s, Some(due));
    Ok(())
}

/// As `programs/frccr` `recovery_finish`: permissionless once the wait is over.
fn recovery_finish(accounts: &[AccountView]) -> ProgramResult {
    let [vault, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    vault_checks(vault)?;
    let s = slot()?;
    let mut d = vault.try_borrow_mut()?;
    let mut v = Vault { d: &mut d };
    v.advance(s);
    m::may_finish(v.mode(), v.claim_at(), s, v.delay()).map_err(merr)?;
    v.d[O_MODE] = MODE_RECOVERY;
    // a recovery-key veto refused while the claim was pending still published its secret: skip that attempt
    let r = O_REC + 8;
    let rj = m::enter_recovery(u32_at(v.d, r), v.attempts());
    put_u32(v.d, r, rj);
    put_u64(v.d, O_CLAIM, 0);
    put_u64(v.d, O_OPEN, NONE);
    v.d[O_CLEN] = 0;
    v.end_session();
    emit_claim_event(&DISC_FINISHED, &v.label(), s, None);
    Ok(())
}

fn poke(accounts: &[AccountView]) -> ProgramResult {
    let [vault, ..] = accounts else { return Err(E::AccountNotEnoughKeys.into()) };
    vault_checks(vault)?;
    let s = slot()?;
    let mut d = vault.try_borrow_mut()?;
    Vault { d: &mut d }.advance(s);
    Ok(())
}
