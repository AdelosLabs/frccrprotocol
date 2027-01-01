//! FR-CCR stateless wallet core (FR-CCR.md section 2.4) with no I/O.
//!
//! A host (browser, phone, CLI) fetches two views of the account, the latest one and the finalized one that all its
//! providers agree on, and asks `decide` what to do. The answer depends only on the key, the request and those views.
//! The tree cache is a speed-up only: no decision reads it except to rebuild values derivable from the key.

pub mod alarms;
pub mod codes;
pub mod readback;
pub mod shares;

use frccr_core as fr;
use fr::{Digest, Params, N};
use std::collections::HashMap;

pub const NONE: u64 = u64::MAX;
pub const MODE_MAIN: u8 = 0;
pub const MODE_RECOVERY: u8 = 1;
pub const MODE_FROZEN: u8 = 2;
const MAX_M: usize = 8;
const RECENT: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Track { pub i: u64, pub j: u32, pub root: Digest }

/// The on-chain account (Anchor `Vault`), decoded from raw account bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vault {
    pub label: [u8; 32],
    pub params: Params,
    pub epoch: u32,
    pub mode: u8,
    pub main: Track,
    pub rec: Track,
    pub open_at: u64,
    pub c: Vec<Digest>,
    pub recent: Vec<[u8; 16]>,
}

pub const VAULT_LEN: usize = 8 + 32 + 1 + 55 + 4 + 1 + 2 * 60 + 8 + 1 + 48 * MAX_M + 16 * RECENT + 1;

struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] { let s = &self.b[self.p..self.p + n]; self.p += n; s }
    fn u8(&mut self) -> u8 { self.take(1)[0] }
    fn u32(&mut self) -> u32 { u32::from_le_bytes(self.take(4).try_into().unwrap()) }
    fn u64(&mut self) -> u64 { u64::from_le_bytes(self.take(8).try_into().unwrap()) }
    fn arr<const K: usize>(&mut self) -> [u8; K] { self.take(K).try_into().unwrap() }
    fn track(&mut self) -> Track { Track { i: self.u64(), j: self.u32(), root: self.arr() } }
}

pub fn decode_vault(b: &[u8]) -> Option<Vault> {
    if b.len() < VAULT_LEN { return None; }
    let mut r = Rd { b, p: 8 };
    let label = r.arr();
    let _bump = r.u8();
    let params = Params { cluster: r.arr(), a_log2: r.u8(), m: r.u8(), dcom: r.u32(), drev: r.u32(), d0: r.u64(), g: r.u32(), cap: r.u8() };
    let epoch = r.u32();
    let mode = r.u8();
    let main = r.track();
    let rec = r.track();
    let open_at = r.u64();
    let c_len = r.u8() as usize;
    if c_len > MAX_M || !params.validate() || mode > MODE_FROZEN { return None; } // the program never writes these
    let all: Vec<Digest> = (0..MAX_M).map(|_| r.arr()).collect();
    let recent: Vec<[u8; 16]> = (0..RECENT).map(|_| r.arr()).collect();
    Some(Vault { label, params, epoch, mode, main, rec, open_at, c: all[..c_len].to_vec(), recent })
}

/// The session fields that follow `recent_pos` in a vault of the current layout (programs/frccr `Session`): the
/// granted key (an ed25519 public key, or for Falcon the hash of its public key), its expiry and lamport budget, the
/// scheme, and the Falcon counter, which never resets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Session { pub key: [u8; 32], pub expires_slot: u64, pub cap: u64, pub spent: u64, pub scheme: u8, pub seq: u64 }

pub const SCHEME_ED25519: u8 = 0;
pub const SCHEME_FALCON512: u8 = 1;
/// Hash-only quick pay: a tree of Winternitz one-time keys (frccr_core::guard::wots).
pub const SCHEME_WOTS: u8 = 2;
/// A vault of the current layout: the 1,127 bytes above, then 65 bytes of `Session`.
pub const VAULT_LEN_SESSIONS: usize = VAULT_LEN + 32 + 8 + 8 + 8 + 1 + 8;

impl Session {
    /// A session can move funds only while its key is set: an ended session is all zero but its counter, and its
    /// scheme then reads as Ed25519 (0), so the key, not the scheme, says whether one is live.
    pub fn live(&self) -> bool { self.key != [0; 32] }
}

/// A vault of the layout with recovery claims: the session, then 8 bytes, the slot a pending claim started (0: none).
pub const VAULT_LEN_CLAIM: usize = VAULT_LEN_SESSIONS + 8;

/// The slot a pending recovery claim started: Some(0) for none, None for a vault older than claims (migrate it).
pub fn decode_claim(b: &[u8]) -> Option<u64> {
    b.get(VAULT_LEN_SESSIONS..VAULT_LEN_CLAIM).and_then(|s| s.try_into().ok()).map(u64::from_le_bytes)
}

/// The session of a vault of the current layout, or None for an older, shorter vault.
pub fn decode_session(b: &[u8]) -> Option<Session> {
    let s = b.get(VAULT_LEN..VAULT_LEN_SESSIONS)?;
    let mut r = Rd { b: s, p: 0 };
    Some(Session { key: r.arr(), expires_slot: r.u64(), cap: r.u64(), spent: r.u64(), scheme: r.u8(), seq: r.u64() })
}

/// Seed tags for session keys. Falcon's is the one frccr-falcon has always used; Ed25519's is new with the native
/// engine. Both bind the owner's key, so only the owner derives them, and the epoch, so a rotation retires them.
pub const TAG_FALCON_SEED: &[u8] = b"frccr.v2.falcon-seed\0";
pub const TAG_ED25519_SESSION_SEED: &[u8] = b"frccr.v3.ed25519-session-seed\0";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase { Idle, Open, Reveal }

/// The account as the program will see it at `slot`: a due death (attempt timeout) is applied, as the program does.
#[derive(Clone, Debug)]
pub struct Projected { pub v: Vault, pub phase: Phase, pub track: u8 }

pub fn project(v: &Vault, slot: u64) -> Projected {
    let mut v = v.clone();
    let (d, r) = (v.params.dcom as u64, v.params.drev as u64);
    let (close, end) = (v.open_at.saturating_add(d), v.open_at.saturating_add(d).saturating_add(r));
    let mut phase = if v.open_at == NONE { Phase::Idle } else if slot <= close { Phase::Open }
        else if slot <= end { Phase::Reveal } else {
            if v.mode != MODE_FROZEN {
                let rec = v.mode == MODE_RECOVERY;
                let t = if rec { &mut v.rec } else { &mut v.main };
                t.j = t.j.saturating_add(1);
                let exhausted = t.j as u64 >= v.params.attempts();
                v.open_at = NONE;
                v.c.clear();
                if exhausted {
                    v.mode = if rec { MODE_FROZEN } else { MODE_RECOVERY };
                    // the program skips the recovery attempt that was current (frccr_core::machine::enter_recovery)
                    if !rec { v.rec.j = fr::machine::enter_recovery(v.rec.j, v.params.attempts()); }
                }
            }
            Phase::Idle
        };
    if v.mode == MODE_FROZEN { phase = Phase::Idle; }
    let track = if v.mode == MODE_RECOVERY { fr::TRACK_RECOVERY } else { fr::TRACK_MAIN };
    Projected { v, phase, track }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitOut { pub track: u8, pub i: u64, pub j: u32, pub digest: Digest }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevealOut { pub track: u8, pub i: u64, pub j: u32, pub secret: Digest, pub head: Digest, pub path: Vec<Digest>, pub action: Vec<u8> }

// One Decision is returned per step and consumed at once, so the size of its largest variant costs nothing.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decision { Done, Wait, Act { commit: Option<CommitOut>, reveal: Option<RevealOut> } }

#[derive(Debug, PartialEq, Eq)]
pub enum WalletError { BadVault, BadKind, BadParams, BadAttempt, StrictNeedsLongerReveal, NoCheckpoint }

impl core::fmt::Display for WalletError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            WalletError::BadVault => "the account's bytes do not decode",
            WalletError::BadKind => "the action does not decode",
            WalletError::BadParams => "the account's parameters are not valid",
            WalletError::BadAttempt => "that attempt is not in the cell",
            WalletError::StrictNeedsLongerReveal => "quantum-strict needs a reveal phase of at least 192 slots",
            WalletError::NoCheckpoint => "no post-quantum checkpoint is being made, so a quantum-strict account cannot release: it waits for one",
        })
    }
}

pub struct Wallet {
    key: fr::Key,
    pub label: [u8; 32],
    pub track: u8,
    pub params: Params,
    pub program: [u8; 32],
    /// Quantum-strict release (docs/QUANTUM-STRICT.md): a secret leaves only once a post-quantum finality checkpoint,
    /// read in the same snapshot as the finalized vault, is at or past the close. Off by default.
    pub quantum_strict: bool,
    cache: HashMap<(u32, u64), fr::CellTree>,
}

/// The shortest reveal phase quantum-strict accepts: three Afterglow checkpoints (64 slots each). A shorter phase would
/// usually end before a checkpoint passes the close, and the attempt would die every time.
pub const STRICT_MIN_DREV: u32 = fr::STRICT_MIN_DREV;

/// The key and every cached tree (built from it) are wiped when the wallet goes, so a dropped wallet leaves no
/// copy of either in freed memory.
impl Drop for Wallet {
    fn drop(&mut self) {
        use zeroize::Zeroize as _;
        self.key.zeroize();
        self.wipe_cache();
    }
}

impl Wallet {
    /// Wipe then empty the tree cache.
    fn wipe_cache(&mut self) {
        use zeroize::Zeroize as _;
        for tree in self.cache.values_mut() {
            tree.for_each_node_mut(|d| d.zeroize());
        }
        self.cache.clear();
    }

    /// `label` is the account's name (derived from the main key with `fr::label`); a recovery device passes the main
    /// label and its own recovery key.
    pub fn new(key: fr::Key, label: [u8; 32], track: u8, params: Params, program: [u8; 32]) -> Self {
        Wallet { key, label, track, params, program, quantum_strict: false, cache: HashMap::new() }
    }

    /// Take the parameters the account was registered with. Every tree built under the old ones is wiped, since a
    /// commitment or reveal made with the wrong parameter hash can never verify.
    pub fn set_params(&mut self, params: Params) {
        if params != self.params {
            self.wipe_cache();
            self.params = params;
        }
    }

    pub fn ctx(&self, epoch: u32, i: u64, j: u32) -> fr::Ctx {
        fr::Ctx { params_hash: self.params.hash(), cluster: self.params.cluster, program: self.program, label: self.label, epoch, track: self.track, i, j }
    }

    /// Cell `i`'s tree in the account's shape, built once and cached. Fails only if the parameters do not validate.
    pub fn tree(&mut self, epoch: u32, i: u64) -> Result<&fr::CellTree, WalletError> {
        if !self.cache.contains_key(&(epoch, i)) {
            if self.cache.len() > 8 { self.wipe_cache(); }
            let base = self.ctx(epoch, i, 0);
            // borrowed, not copied: no stray copy of the key is left on the stack
            let tree = fr::CellTree::build(&self.key, &base, &self.params).ok_or(WalletError::BadParams)?;
            self.cache.insert((epoch, i), tree);
        }
        self.cache.get(&(epoch, i)).ok_or(WalletError::BadParams)
    }

    pub fn root(&mut self, epoch: u32, i: u64) -> Result<Digest, WalletError> {
        self.tree(epoch, i)?.root().ok_or(WalletError::BadParams)
    }

    /// The path for attempt `j` of cell `i`, of exactly the length the program requires for this account's shape.
    fn path(&mut self, epoch: u32, i: u64, j: u32) -> Result<Vec<Digest>, WalletError> {
        self.tree(epoch, i)?.path(j).ok_or(WalletError::BadAttempt)
    }

    /// The credential of attempt (i, j) on this wallet's track, revealed directly: the secret, its head and the path
    /// to the cell's root. Used only by a recovery claim (programs/frccr `recovery_claim`), whose sole effect is to
    /// start a timer, so the secret needs no commitment first. The program retires the attempt in the same step.
    pub fn claim_parts(&mut self, epoch: u32, i: u64, j: u32) -> Result<(Digest, Digest, Vec<Digest>), WalletError> {
        let cx = self.ctx(epoch, i, j);
        let s = fr::secret(&self.key, &cx);
        let hd = fr::head(&cx, &s);
        Ok((s, hd, self.path(epoch, i, j)?))
    }

    /// Seed of session key number `n` in `epoch`. The wallet's convention is that a grant executed at main-track cell
    /// `i` uses `n = i`: each cell executes one action, so numbers never repeat within an epoch, and any device finds
    /// the live key by deriving from the current cell downwards until one matches the vault. An Ed25519 key uses the
    /// first 32 bytes as its secret seed; a Falcon seed goes to `frccr_falcon::keypair`.
    pub fn session_seed(&self, scheme: u8, epoch: u32, n: u32) -> Digest {
        let tag = if scheme == SCHEME_FALCON512 { TAG_FALCON_SEED } else { TAG_ED25519_SESSION_SEED };
        fr::h(tag, &[&self.key, &self.label, &epoch.to_le_bytes(), &n.to_le_bytes()])
    }

    /// The seed of the Winternitz session granted at (epoch, track, cell), as `frccr_core::guard::wots::seed`.
    pub fn wots_seed(&self, epoch: u32, track: u8, cell: u64) -> [u8; 32] {
        fr::guard::wots::seed(&self.key, &self.label, epoch, track, cell)
    }

    /// Build τ for cell i from a request's kind bytes (the encoding that follows the action header).
    pub fn action(&mut self, epoch: u32, i: u64, request_id: [u8; 16], kind: &[u8]) -> Result<Vec<u8>, WalletError> {
        let next_root = self.root(epoch, i.checked_add(1).ok_or(WalletError::BadAttempt)?)?;
        let hdr = fr::Action { cluster: self.params.cluster, program: self.program, label: self.label, epoch, track: self.track, i,
                               request_id, next_root, kind: fr::Kind::Noop }.encode();
        let mut tau = hdr[..hdr.len() - 1].to_vec(); // drop the Noop kind byte
        tau.extend_from_slice(kind);
        fr::Action::decode(&tau).map_err(|_| WalletError::BadKind)?;
        Ok(tau)
    }

    /// One decision. `latest` = (account bytes at the latest commitment, current slot);
    /// `finalized` = (account bytes every provider agrees on at finalized commitment, the lowest finalized slot).
    pub fn decide(&mut self, request_id: [u8; 16], kind: &[u8], latest: (&[u8], u64), finalized: Option<(&[u8], u64)>)
                  -> Result<Decision, WalletError> {
        self.decide_pq(request_id, kind, latest, finalized, None)
    }

    /// Turn quantum-strict release on. Refused for an account whose reveal phase is too short to outlast a checkpoint.
    pub fn set_quantum_strict(&mut self, on: bool) -> Result<(), WalletError> {
        if on && self.params.drev < STRICT_MIN_DREV { return Err(WalletError::StrictNeedsLongerReveal); }
        self.quantum_strict = on;
        Ok(())
    }

    /// `decide`, with `pq_final`: the slot a post-quantum checkpoint proves final, read in the same snapshot as
    /// `finalized` and agreed by every provider (`frccr_core::afterglow::latest_slot`). Without quantum-strict it is
    /// ignored; with it, no reveal leaves until it is at or past the close, and None never releases.
    pub fn decide_pq(&mut self, request_id: [u8; 16], kind: &[u8], latest: (&[u8], u64), finalized: Option<(&[u8], u64)>,
                     pq_final: Option<u64>) -> Result<Decision, WalletError> {
        // an account whose parameters carry the strict bit requires it on chain, so the wallet follows it
        let strict = self.quantum_strict || self.params.strict();
        // parameters taken from the chain later (set_params) may be too short for strict: refuse, never wait forever
        if strict && self.params.drev < STRICT_MIN_DREV { return Err(WalletError::StrictNeedsLongerReveal); }
        let lv = decode_vault(latest.0).ok_or(WalletError::BadVault)?;
        let fv = match finalized { Some((b, f)) => Some((decode_vault(b).ok_or(WalletError::BadVault)?, f)), None => None };
        if let Some((f, _)) = &fv { if f.recent.contains(&request_id) { return Ok(Decision::Done); } }
        if lv.recent.contains(&request_id) { return Ok(Decision::Wait); } // Rule D2
        let t = project(&lv, latest.1);
        if t.v.mode == MODE_FROZEN || t.track != self.track { return Ok(Decision::Wait); }
        let cur = if self.track == fr::TRACK_RECOVERY { t.v.rec } else { t.v.main };
        let (epoch, i, j) = (t.v.epoch, cur.i, cur.j);
        let cx = self.ctx(epoch, i, j);
        let s = fr::secret(&self.key, &cx);
        let tau = self.action(epoch, i, request_id, kind)?;
        let c = fr::commitment(&cx, &tau, &s);

        let commit = ((t.phase == Phase::Idle || t.phase == Phase::Open) && !t.v.c.contains(&c))
            .then_some(CommitOut { track: self.track, i, j, digest: c });
        // a strict account never reveals on the time fallback, so a new attempt is worth starting only while a checkpoint
        // is being made (one within the last reveal phase). Without this the attempt dies and the wallet commits again,
        // paying each time, for as long as no checkpoint exists.
        if strict && commit.is_some() && !pq_final.is_some_and(|p| latest.1.saturating_sub(p) <= self.params.drev as u64) {
            return Err(WalletError::NoCheckpoint);
        }

        // Rule D: the credential leaves only when the agreed finalized view shows this attempt closed with our digest
        let mut reveal = None;
        if let Some((f, fslot)) = &fv {
            let ft = if self.track == fr::TRACK_RECOVERY { f.rec } else { f.main };
            let same = f.mode == t.v.mode && f.epoch == epoch && ft.i == i && ft.j == j;
            let close = f.open_at.saturating_add(self.params.dcom as u64);
            let closed = f.open_at != NONE && *fslot >= close;
            let pq_ok = !strict || pq_final.is_some_and(|p| f.open_at != NONE && p >= close);
            if same && closed && pq_ok && f.c.contains(&c) && t.phase == Phase::Reveal {
                let hd = fr::head(&cx, &s);
                let path = self.path(epoch, i, j)?;
                reveal = Some(RevealOut { track: self.track, i, j, secret: s, head: hd, path, action: tau });
            }
        }
        Ok(if commit.is_none() && reveal.is_none() { Decision::Wait } else { Decision::Act { commit, reveal } })
    }

    /// Pipelining: the commitment for the next request at cell i+1, attempt 0, to send in the same transaction as
    /// `after`, the reveal of cell i. The reveal makes that cell current, so the commit lands with it, and in steady
    /// state an action costs one transaction. None on the recovery track and after a Rotate (a new epoch and roots),
    /// where the next request goes through `decide` as usual. Committing early releases nothing: Rule D still
    /// governs the next reveal.
    pub fn next_commit(&mut self, after: &RevealOut, request_id: [u8; 16], kind: &[u8]) -> Result<Option<CommitOut>, WalletError> {
        let a = fr::Action::decode(&after.action).map_err(|_| WalletError::BadKind)?;
        if after.track != fr::TRACK_MAIN || matches!(a.kind, fr::Kind::Rotate { .. } | fr::Kind::Solo(_)) { return Ok(None); }
        let n = after.i + 1;
        let cx = self.ctx(a.epoch, n, 0);
        let tau = self.action(a.epoch, n, request_id, kind)?;
        Ok(Some(CommitOut { track: self.track, i: n, j: 0, digest: fr::commitment(&cx, &tau, &fr::secret(&self.key, &cx)) }))
    }
}

/// Encode a vault the way the program stores it (tests and simulators).
pub fn encode_vault(v: &Vault) -> Vec<u8> {
    let mut b = vec![0u8; 8];
    b.extend_from_slice(&v.label);
    b.push(255);
    b.extend_from_slice(&v.params.encode());
    b.extend_from_slice(&v.epoch.to_le_bytes());
    b.push(v.mode);
    for t in [v.main, v.rec] { b.extend_from_slice(&t.i.to_le_bytes()); b.extend_from_slice(&t.j.to_le_bytes()); b.extend_from_slice(&t.root); }
    b.extend_from_slice(&v.open_at.to_le_bytes());
    b.push(v.c.len() as u8);
    for k in 0..MAX_M { b.extend_from_slice(v.c.get(k).unwrap_or(&[0; N])); }
    for k in 0..RECENT { b.extend_from_slice(v.recent.get(k).unwrap_or(&[0; 16])); }
    b.push(0);
    b
}

#[cfg(test)]
mod tests {
    use super::*;

    const KIND: [u8; 1] = [3]; // Noop
    fn setup() -> (Wallet, Vault) { setup_drev(20) }

    fn setup_drev(drev: u32) -> (Wallet, Vault) {
        let p = Params { cluster: [7; 32], a_log2: 2, m: 2, dcom: 4, drev, d0: 1, g: 1, cap: 2 };
        let key = [5u8; fr::KEY_LEN];
        let lbl = fr::label(&key);
        let mut w = Wallet::new(key, lbl, fr::TRACK_MAIN, p, [9; 32]);
        let root = w.root(0, 0).unwrap();
        let v = Vault { label: lbl, params: p, epoch: 0, mode: 0, main: Track { i: 0, j: 0, root }, rec: Track { i: 0, j: 0, root: [0; N] },
                        open_at: NONE, c: vec![], recent: vec![[0; 16]; RECENT] };
        (w, v)
    }
    fn digest_for(w: &mut Wallet, v: &Vault, id: [u8; 16]) -> Digest {
        let cx = w.ctx(v.epoch, v.main.i, v.main.j);
        let s = fr::secret(&w.key, &cx);
        let tau = w.action(v.epoch, v.main.i, id, &KIND).unwrap();
        fr::commitment(&cx, &tau, &s)
    }

    #[test]
    fn layout_round_trips() {
        let (_, v) = setup();
        let b = encode_vault(&v);
        assert_eq!(b.len(), VAULT_LEN);
        assert_eq!(decode_vault(&b).unwrap(), v);
    }

    #[test]
    fn idle_account_gets_a_commit_and_no_reveal() {
        let (mut w, v) = setup();
        match w.decide([1; 16], &KIND, (&encode_vault(&v), 100), Some((&encode_vault(&v), 90))).unwrap() {
            Decision::Act { commit: Some(_), reveal: None } => {}
            d => panic!("{d:?}"),
        }
    }

    #[test]
    fn quantum_strict_waits_for_a_post_quantum_checkpoint_past_the_close() {
        let (mut short, _) = setup();
        assert_eq!(short.set_quantum_strict(true), Err(WalletError::StrictNeedsLongerReveal), "a 20-slot reveal phase is too short");
        let (mut w, mut v) = setup_drev(STRICT_MIN_DREV);
        w.set_quantum_strict(true).unwrap();
        let id = [1; 16];
        let c = digest_for(&mut w, &v, id);
        v.open_at = 100; v.c = vec![c];
        let b = encode_vault(&v);
        // classical finality is past the close (100 + 4), but no checkpoint, or one before the close: wait
        assert_eq!(w.decide(id, &KIND, (&b, 110), Some((&b, 108))).unwrap(), Decision::Wait, "decide alone never releases");
        assert_eq!(w.decide_pq(id, &KIND, (&b, 110), Some((&b, 108)), None).unwrap(), Decision::Wait);
        assert_eq!(w.decide_pq(id, &KIND, (&b, 110), Some((&b, 108)), Some(103)).unwrap(), Decision::Wait);
        // a checkpoint never stands in for classical finality and the rest of Rule D
        assert_eq!(w.decide_pq(id, &KIND, (&b, 110), Some((&b, 103)), Some(200)).unwrap(), Decision::Wait);
        match w.decide_pq(id, &KIND, (&b, 110), Some((&b, 108)), Some(104)).unwrap() {
            Decision::Act { reveal: Some(r), .. } => assert_eq!(fr::root_from_path(&w.ctx(0, 0, 0), &r.head, &r.path), v.main.root),
            d => panic!("{d:?}"),
        }
        // turned off, the checkpoint is ignored
        w.set_quantum_strict(false).unwrap();
        assert!(matches!(w.decide(id, &KIND, (&b, 110), Some((&b, 108))).unwrap(), Decision::Act { reveal: Some(_), .. }));
    }

    #[test]
    fn quantum_strict_starts_no_attempt_while_no_checkpoint_is_being_made() {
        let (mut w, v) = setup_drev(STRICT_MIN_DREV);
        w.set_quantum_strict(true).unwrap();
        let id = [1; 16];
        let b = encode_vault(&v); // idle: a commit would be next
        assert_eq!(w.decide_pq(id, &KIND, (&b, 1000), Some((&b, 990)), None), Err(WalletError::NoCheckpoint), "no checkpoint at all");
        let stale = 1000 - STRICT_MIN_DREV as u64 - 1;
        assert_eq!(w.decide_pq(id, &KIND, (&b, 1000), Some((&b, 990)), Some(stale)), Err(WalletError::NoCheckpoint),
            "the last checkpoint is older than one reveal phase");
        assert!(matches!(w.decide_pq(id, &KIND, (&b, 1000), Some((&b, 990)), Some(stale + 1)).unwrap(), Decision::Act { commit: Some(_), .. }),
            "a recent checkpoint: commit");
        // an ordinary account commits whatever the checkpoints do
        w.set_quantum_strict(false).unwrap();
        assert!(matches!(w.decide_pq(id, &KIND, (&b, 1000), Some((&b, 990)), None).unwrap(), Decision::Act { commit: Some(_), .. }));
    }

    #[test]
    fn an_account_with_the_strict_bit_is_strict_whatever_the_wallet_says() {
        let (mut w, mut v) = setup_drev(STRICT_MIN_DREV);
        w.params.a_log2 |= fr::SHAPE_STRICT;
        v.params = w.params;
        let id = [1; 16];
        let c = digest_for(&mut w, &v, id);
        v.open_at = 100; v.c = vec![c];
        let b = encode_vault(&v);
        assert!(!w.quantum_strict);
        assert_eq!(w.decide(id, &KIND, (&b, 110), Some((&b, 108))).unwrap(), Decision::Wait);
        assert!(matches!(w.decide_pq(id, &KIND, (&b, 110), Some((&b, 108)), Some(104)).unwrap(), Decision::Act { reveal: Some(_), .. }));
        // the same bit with a reveal phase too short is refused, not waited on
        w.params.drev = STRICT_MIN_DREV - 1;
        assert_eq!(w.decide(id, &KIND, (&b, 110), Some((&b, 108))), Err(WalletError::StrictNeedsLongerReveal));
    }

    #[test]
    fn rule_d_reveals_only_from_a_finalized_closed_window_containing_our_digest() {
        let (mut w, mut v) = setup();
        let id = [1; 16];
        let c = digest_for(&mut w, &v, id);
        v.open_at = 100; v.c = vec![c];
        let b = encode_vault(&v);
        // latest says reveal phase, but finality has not reached the close (100 + 4)
        let d = w.decide(id, &KIND, (&b, 106), Some((&b, 103))).unwrap();
        assert_eq!(d, Decision::Wait, "must not reveal before the close is final");
        // no finalized view at all (providers disagree)
        assert_eq!(w.decide(id, &KIND, (&b, 106), None).unwrap(), Decision::Wait);
        // finalized view has the close but NOT our digest (a fork dropped it)
        let mut f = v.clone(); f.c = vec![[9; N]];
        assert_eq!(w.decide(id, &KIND, (&b, 106), Some((&encode_vault(&f), 104))).unwrap(), Decision::Wait);
        // everything in place: reveal
        match w.decide(id, &KIND, (&b, 106), Some((&b, 104))).unwrap() {
            Decision::Act { reveal: Some(r), .. } => {
                assert_eq!(fr::root_from_path(&w.ctx(0, 0, 0), &r.head, &r.path), v.main.root);
                assert_eq!(fr::commitment(&w.ctx(0, 0, 0), &r.action, &r.secret), c);
            }
            d => panic!("{d:?}"),
        }
    }

    #[test]
    fn a_pipelined_commit_is_the_one_decide_would_make_at_the_next_cell() {
        let (mut w, mut v) = setup();
        let (id, next) = ([1; 16], [2; 16]);
        let c = digest_for(&mut w, &v, id);
        v.open_at = 100; v.c = vec![c];
        let b = encode_vault(&v);
        let r = match w.decide(id, &KIND, (&b, 106), Some((&b, 104))).unwrap() {
            Decision::Act { reveal: Some(r), .. } => r,
            d => panic!("{d:?}"),
        };
        let p = w.next_commit(&r, next, &KIND).unwrap().expect("main track, not a rotate");
        // the account after the reveal: cell 1 current, attempt 0, window idle
        let mut after = v.clone();
        after.main = Track { i: 1, j: 0, root: w.root(0, 1).unwrap() }; after.open_at = NONE; after.c = vec![]; after.recent[0] = id;
        let ab = encode_vault(&after);
        match w.decide(next, &KIND, (&ab, 107), Some((&ab, 105))).unwrap() {
            Decision::Act { commit: Some(c2), reveal: None } => assert_eq!(c2, p),
            d => panic!("{d:?}"),
        }
        // with the pipelined digest already in the window, decide commits nothing more
        after.open_at = 106; after.c = vec![p.digest];
        assert_eq!(w.decide(next, &KIND, (&encode_vault(&after), 107), None).unwrap(), Decision::Wait);
    }

    #[test]
    fn rule_d2_waits_when_the_latest_view_already_executed_the_request() {
        let (mut w, mut v) = setup();
        let id = [1; 16];
        let fin = encode_vault(&v);
        v.recent[0] = id; v.main.i = 1;
        assert_eq!(w.decide(id, &KIND, (&encode_vault(&v), 50), Some((&fin, 40))).unwrap(), Decision::Wait);
        assert_eq!(w.decide(id, &KIND, (&encode_vault(&v), 50), Some((&encode_vault(&v), 45))).unwrap(), Decision::Done);
    }

    #[test]
    fn a_due_death_moves_to_the_next_attempt_with_a_different_digest() {
        let (mut w, mut v) = setup();
        let id = [1; 16];
        let c0 = digest_for(&mut w, &v, id);
        v.open_at = 100; v.c = vec![[8; N], [9; N]]; // a full window of junk
        let b = encode_vault(&v);
        match w.decide(id, &KIND, (&b, 125), None).unwrap() { // 125 > 100 + 4 + 20: dead
            Decision::Act { commit: Some(co), .. } => { assert_eq!(co.j, 1); assert_ne!(co.digest, c0); }
            d => panic!("{d:?}"),
        }
    }

    #[test]
    fn a_main_device_waits_in_recovery_and_frozen_modes() {
        let (mut w, mut v) = setup();
        v.mode = MODE_RECOVERY;
        assert_eq!(w.decide([1; 16], &KIND, (&encode_vault(&v), 10), None).unwrap(), Decision::Wait);
        v.mode = MODE_FROZEN;
        assert_eq!(w.decide([1; 16], &KIND, (&encode_vault(&v), 10), None).unwrap(), Decision::Wait);
    }

    #[test]
    fn malformed_inputs_are_errors_not_panics() {
        let (mut w, v) = setup();
        assert_eq!(w.decide([1; 16], &[9], (&encode_vault(&v), 1), None), Err(WalletError::BadKind));
        assert_eq!(w.decide([1; 16], &KIND, (&[0u8; 10], 1), None), Err(WalletError::BadVault));
    }
}
