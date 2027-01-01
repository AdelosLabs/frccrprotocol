//! FR-CCR core: the exact byte formats and hash constructions of the protocol.
//!
//! References are to the paper, "Frozen, Not Stolen: Hash-Only Accounts with Stateless Wallets and Paid, Bounded Freezing" (Sections 3 and 4),
//! and to the shared vectors in `vectors/frccr-v2.json`, which any other implementation must reproduce.
//! Where the code departs from the paper's notation, the item says so under "Deviation".
//!
//! * Every hash is a 384-bit interface built from two domain-separated Keccak-256 calls
//!   (`H(tag, x) = Keccak256(0x00 || tag || x) || Keccak256(0x01 || tag || x)[..16]`). On Solana this uses the
//!   keccak256 syscall; off chain the same crate uses a software Keccak, so both sides share one definition.
//!   Keccak, not SHA-256: joining two Merkle-Damgard outputs falls to Joux multicollisions (about 2^134 classical,
//!   2^91 quantum for a collision), while Keccak's 512-bit capacity keeps a two-call sponge at its 384-bit output
//!   bound. Keccak is also the permutation behind SHA3-384, and EVM has it natively (see docs/CROSS-CHAIN.md).
//! * Every encoding is fixed-width or length-prefixed, starting with a NUL-terminated tag, so encodings are injective
//!   and tags are prefix-free across roles.
//! * Nothing here holds state. Wallets derive everything from the key and the ledger.

pub mod afterglow;
pub mod finality;
pub mod guard;
pub mod machine;

pub const N: usize = 48; // 384-bit outputs
pub type Digest = [u8; N];

pub const TAG_SECRET: &[u8] = b"frccr.v2.secret\0";
pub const TAG_HEAD: &[u8] = b"frccr.v2.head\0";
pub const TAG_LEAF: &[u8] = b"frccr.v2.leaf\0";
pub const TAG_NODE: &[u8] = b"frccr.v2.node\0";
pub const TAG_COMMIT: &[u8] = b"frccr.v2.commit\0";
pub const TAG_CTX: &[u8] = b"frccr.v2.ctx\0";
pub const TAG_ACTION: &[u8] = b"frccr.v2.action\0";
pub const TAG_LABEL: &[u8] = b"frccr.v2.label\0";
pub const TAG_PARAMS: &[u8] = b"frccr.v2.params\0";

/// Top bit of `Params::a_log2`: the account's cells use the banded tree. Bound into the parameter hash.
pub const SHAPE_BANDED: u8 = 0x80;
/// Bits between the shape bit and the height, which must be zero.
pub const SHAPE_RESERVED: u8 = 0x20;
/// Quantum-strict account (docs/QUANTUM-STRICT.md): a reveal before the time fallback needs Afterglow's post-quantum
/// checkpoint past the close; vote witnesses do not count, and the fallback is half the reveal phase. Needs a reveal
/// phase of at least `STRICT_MIN_DREV` slots.
pub const SHAPE_STRICT: u8 = 0x40;
pub const STRICT_MIN_DREV: u32 = 192;
/// The largest tree height `Params::validate` accepts.
pub const MAX_HEIGHT: u8 = 20;

pub const TRACK_MAIN: u8 = 0;
pub const TRACK_RECOVERY: u8 = 1;

/// H(tag, parts) with a 384-bit output. Paper Section 3.1: H(x) = K(0 || x) || K(1 || x)[..16] with K = Keccak-256.
///
/// The paper's H_0, H_1, H_2 and F are this one function under different role tags (Section 3, Notation), so they
/// are independent oracles as long as no tag is a prefix of another. Every tag ends in NUL, which guarantees that.
pub fn h(tag: &[u8], parts: &[&[u8]]) -> Digest {
    let mut v: Vec<&[u8]> = Vec::with_capacity(parts.len() + 2);
    v.push(&[0u8]);
    v.push(tag);
    v.extend_from_slice(parts);
    let a = solana_keccak_hasher::hashv(&v).to_bytes();
    v[0] = &[1u8];
    let b = solana_keccak_hasher::hashv(&v).to_bytes();
    let mut out = [0u8; N];
    out[..32].copy_from_slice(&a);
    out[32..].copy_from_slice(&b[..16]);
    out
}

/// Per-account parameters. Fixed at registration and bound into every context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub cluster: [u8; 32], // e.g. SHA-256("solana-devnet"); there is no chain id syscall
    pub a_log2: u8,        // attempts per cell = 2^height(); the top bit selects the banded tree (SHAPE_BANDED)
    pub m: u8,             // eligible digests per attempt
    pub dcom: u32,         // window length, slots
    pub drev: u32,         // reveal phase length, slots
    pub d0: u64,           // base deposit, lamports
    pub g: u32,            // deposit doubles every g attempts
    pub cap: u8,           // at most 2^cap times d0
}

impl Params {
    pub fn encode(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(60);
        b.extend_from_slice(&self.cluster);
        b.push(self.a_log2);
        b.push(self.m);
        b.extend_from_slice(&self.dcom.to_le_bytes());
        b.extend_from_slice(&self.drev.to_le_bytes());
        b.extend_from_slice(&self.d0.to_le_bytes());
        b.extend_from_slice(&self.g.to_le_bytes());
        b.push(self.cap);
        b
    }
    /// The `params` field of the context (paper Section 4.1).
    pub fn hash(&self) -> Digest { h(TAG_PARAMS, &[&self.encode()]) }
    /// `n`: the cell holds `2^n` attempts. Never shift by `a_log2` itself, which carries the shape bit.
    pub fn height(&self) -> u8 { self.a_log2 & !(SHAPE_BANDED | SHAPE_STRICT) }
    pub fn strict(&self) -> bool { self.a_log2 & SHAPE_STRICT != 0 }
    /// Whether cells use the banded tree (docs/SKEWED-TREE.md) instead of the flat one.
    pub fn banded(&self) -> bool { self.a_log2 & SHAPE_BANDED != 0 }
    pub fn attempts(&self) -> u64 { 1u64 << self.height() }
    /// The exact path length a reveal of attempt `j` must carry, or `None` if `j` is not an attempt of this cell.
    pub fn path_len(&self, j: u32) -> Option<usize> {
        let n = self.height();
        if self.banded() { banded_path_len(j, n) } else if u64::from(j) < self.attempts() { Some(usize::from(n)) } else { None }
    }
    pub fn deposit(&self, j: u32) -> u64 {
        let k = (j / self.g.max(1)).min(self.cap as u32);
        self.d0.saturating_mul(1u64 << k)
    }
    pub fn validate(&self) -> bool {
        (1..=MAX_HEIGHT).contains(&self.height()) && self.a_log2 & SHAPE_RESERVED == 0 && (!self.strict() || self.drev >= STRICT_MIN_DREV) && (1..=8).contains(&self.m) && (1..=10_000).contains(&self.dcom)
            && (1..=100_000).contains(&self.drev) && self.g >= 1 && self.cap <= 20
    }
}

/// The account label e (paper Section 4.1): derived from the main key, unpredictable before registration, so nobody
/// can squat it. The first 32 bytes of H(label; k), so it can name a program-derived address.
pub fn label(key: &Key) -> [u8; 32] {
    let d = h(TAG_LABEL, &[key]);
    let mut o = [0u8; 32];
    o.copy_from_slice(&d[..32]);
    o
}

pub const TAG_SEED_MAIN: &[u8] = b"frccr.v3.seedkey.main\0";
pub const TAG_SEED_RECOVERY: &[u8] = b"frccr.v3.seedkey.recovery\0";

/// FR-CCR keys from an existing Ed25519 wallet's 32-byte seed (the first half of a Solana keypair file), so the seed
/// the owner already keeps is the only backup. A quantum attacker who recovers the Ed25519 scalar from the public key
/// still has to invert a hash to reach the seed. Optional: any 64-byte keys work with the registry.
///
/// A key made this way has at most the seed's 256 bits of entropy, not 512: the key term of the security bound is then
/// that of a 256-bit key. Fresh random 64-byte keys are the ones the 512-bit figures describe.
pub fn seed_keys(seed: &[u8; 32]) -> (Key, Key) {
    (key_from(TAG_SEED_MAIN, seed), key_from(TAG_SEED_RECOVERY, seed))
}

/// A 64-byte key from two domain-separated evaluations of H (each 48 bytes): the first in full, then 16 bytes of the second.
fn key_from(tag: &[u8], seed: &[u8]) -> Key {
    let a = h(tag, &[seed, &[0u8]]);
    let b = h(tag, &[seed, &[1u8]]);
    let mut k = [0u8; KEY_LEN];
    k[..N].copy_from_slice(&a);
    k[N..].copy_from_slice(&b[..KEY_LEN - N]);
    k
}

/// The context of one attempt, ctx_{i,j} (paper Section 4.1): binds cluster, program, account, rotation epoch, track,
/// cell, attempt and parameters.
///
/// Deviation: the paper lists the fields as (cluster, program, e, epoch, t, i, j, params); the encoding puts the
/// params hash first. Both orders are injective and fixed-width, so the security argument is unchanged.
#[derive(Clone, Copy, Debug)]
pub struct Ctx {
    pub params_hash: Digest,
    pub cluster: [u8; 32],
    pub program: [u8; 32],
    pub label: [u8; 32],
    pub epoch: u32,
    pub track: u8,
    pub i: u64,
    pub j: u32,
}

impl Ctx {
    pub fn encode(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(TAG_CTX.len() + 48 + 32 * 3 + 4 + 1 + 8 + 4);
        b.extend_from_slice(TAG_CTX);
        b.extend_from_slice(&self.params_hash);
        b.extend_from_slice(&self.cluster);
        b.extend_from_slice(&self.program);
        b.extend_from_slice(&self.label);
        b.extend_from_slice(&self.epoch.to_le_bytes());
        b.push(self.track);
        b.extend_from_slice(&self.i.to_le_bytes());
        b.extend_from_slice(&self.j.to_le_bytes());
        b
    }
}

/// The attempt secret s_{i,j} = F_k(Enc(secret; ctx_{i,j})) (paper Section 4.1), with F_k(x) = H(secret; k, x) as in
/// Fact 4. It leaves the wallet only in a reveal, and only after the attempt's close is final (Rule D, Section 4.3).
pub fn secret(key: &Key, ctx: &Ctx) -> Digest { h(TAG_SECRET, &[key, &ctx.encode()]) }

/// The attempt head h_{i,j} = H_0(Enc(head; ctx_{i,j}, s_{i,j})) (paper Section 4.1). Public once the cell's tree is.
pub fn head(ctx: &Ctx, s: &Digest) -> Digest { h(TAG_HEAD, &[&ctx.encode(), s]) }

fn cell_prefix(ctx: &Ctx) -> Vec<u8> {
    let mut b = Vec::with_capacity(32 + 4 + 1 + 8);
    b.extend_from_slice(&ctx.label);
    b.extend_from_slice(&ctx.epoch.to_le_bytes());
    b.push(ctx.track);
    b.extend_from_slice(&ctx.i.to_le_bytes());
    b
}

/// Leaf j of cell i: H_2(Enc(leaf; e, epoch, t, i, j, h_{i,j})) (paper Section 4.1).
pub fn leaf(ctx: &Ctx, hd: &Digest) -> Digest {
    h(TAG_LEAF, &[&cell_prefix(ctx), &ctx.j.to_le_bytes(), hd])
}

/// Inner node: H_2(Enc(node; e, epoch, t, i, level, index, l, r)) (paper Section 4.1). Binding the position stops a
/// node from being replayed at another level or index of the same tree.
pub fn node(cell: &[u8], level: u8, index: u32, l: &Digest, r: &Digest) -> Digest {
    h(TAG_NODE, &[cell, &[level], &index.to_le_bytes(), l, r])
}

/// The root a reveal proves for attempt `ctx.j` (paper Section 4.2, the reveal check). The caller compares it with
/// the cell's stored root over all 48 bytes; `vectors/frccr-v2.json` has a trap path that differs only in its last
/// bit, so a compare that stops early fails the shared vectors.
pub fn root_from_path(ctx: &Ctx, hd: &Digest, path: &[Digest]) -> Digest {
    let cell = cell_prefix(ctx);
    let mut acc = leaf(ctx, hd);
    let mut idx = ctx.j;
    for (lvl, sib) in path.iter().enumerate() {
        let parent = idx >> 1;
        acc = if idx & 1 == 0 { node(&cell, lvl as u8, parent, &acc, sib) } else { node(&cell, lvl as u8, parent, sib, &acc) };
        idx = parent;
    }
    acc
}

/// Build a whole cell tree from the key: returns all levels (level 0 = leaves). Used by wallets and tests.
pub fn build_tree(key: &Key, base: &Ctx, a_log2: u8) -> Vec<Vec<Digest>> {
    let n = 1usize << a_log2;
    let cell = cell_prefix(base);
    let mut levels = vec![(0..n as u32).map(|j| {
        let c = Ctx { j, ..*base };
        leaf(&c, &head(&c, &secret(key, &c)))
    }).collect::<Vec<_>>()];
    for lvl in 0..a_log2 {
        let prev = &levels[lvl as usize];
        let next = (0..prev.len() / 2).map(|k| node(&cell, lvl, k as u32, &prev[2 * k], &prev[2 * k + 1])).collect();
        levels.push(next);
    }
    levels
}

/// The authentication path for attempt `j`: the sibling at each level, leaves first.
// The index is the tree level, and the root level is deliberately not visited; an attribute, not a rewrite, because
// this crate is compiled into the deployed program and its code must not change outside a program upgrade.
#[allow(clippy::needless_range_loop)]
pub fn path(levels: &[Vec<Digest>], j: u32) -> Vec<Digest> {
    let mut out = vec![];
    let mut idx = j as usize;
    for lvl in 0..levels.len() - 1 {
        out.push(levels[lvl][idx ^ 1]);
        idx >>= 1;
    }
    out
}

/// R_i, the root of a tree from `build_tree`.
pub fn root(levels: &[Vec<Digest>]) -> Digest { levels[levels.len() - 1][0] }

// The banded attempt tree lives in `banded` under its own lint wall; these are the context-level entry points.
pub mod banded;
pub use banded::{slot, Slot, TAG_BNODE, TAG_SPINE};

/// The exact path length a banded reveal of attempt `j` must carry (`banded::path_len`).
pub fn banded_path_len(j: u32, n: u8) -> Option<usize> { banded::path_len(j, n) }

/// The root a reveal proves for attempt `ctx.j` in a banded cell of `2^n` attempts, or `None` if the path does not
/// have exactly the length `banded_path_len` gives.
pub fn banded_root_from_path(ctx: &Ctx, hd: &Digest, path: &[Digest], n: u8) -> Option<Digest> {
    banded::root_from_path(&cell_prefix(ctx), ctx.j, &leaf(ctx, hd), path, n)
}

/// The root `path` proves for attempt `ctx.j` under the account's tree shape, or `None` if the path's length is not
/// the one `Params::path_len` gives. The one entry point a verifier needs for either shape.
pub fn proved_root(p: &Params, ctx: &Ctx, hd: &Digest, path: &[Digest]) -> Option<Digest> {
    if p.path_len(ctx.j)? != path.len() { return None; }
    if p.banded() { banded_root_from_path(ctx, hd, path, p.height()) } else { Some(root_from_path(ctx, hd, path)) }
}

/// A cell's whole tree in the account's shape, as a wallet holds it. `None` from any method means the request does not
/// fit the cell (an attempt beyond it, or parameters that do not validate); it never panics.
pub enum CellTree {
    Flat(Vec<Vec<Digest>>),
    Banded(banded::Tree),
}

impl CellTree {
    /// Build cell `base.i` from the key, in the shape `p` names. `None` unless `p` validates.
    pub fn build(key: &Key, base: &Ctx, p: &Params) -> Option<CellTree> {
        if !p.validate() { return None; }
        Some(if p.banded() { CellTree::Banded(build_banded(key, base, p.height())?) }
             else { CellTree::Flat(build_tree(key, base, p.height())) })
    }

    pub fn root(&self) -> Option<Digest> {
        match self {
            CellTree::Flat(levels) => levels.last()?.first().copied(),
            CellTree::Banded(t) => t.root(),
        }
    }

    /// The path a reveal of attempt `j` carries, of exactly the length the verifier requires.
    pub fn path(&self, j: u32) -> Option<Vec<Digest>> {
        match self {
            CellTree::Flat(levels) => {
                let leaves = levels.first()?.len();
                if usize::try_from(j).ok()? >= leaves { return None; }
                let mut idx = usize::try_from(j).ok()?;
                let mut out = Vec::with_capacity(levels.len().saturating_sub(1));
                for level in levels.iter().take(levels.len().saturating_sub(1)) {
                    out.push(*level.get(idx ^ 1)?);
                    idx >>= 1;
                }
                Some(out)
            }
            CellTree::Banded(t) => t.path(j),
        }
    }

    /// Visit every node, so a wallet can wipe the tree before dropping it.
    pub fn for_each_node_mut(&mut self, mut f: impl FnMut(&mut Digest)) {
        match self {
            CellTree::Flat(levels) => levels.iter_mut().flatten().for_each(&mut f),
            CellTree::Banded(t) => t.for_each_node_mut(f),
        }
    }
}

/// Build a banded cell from the key. Used by wallets and tests.
pub fn build_banded(key: &Key, base: &Ctx, n: u8) -> Option<banded::Tree> {
    banded::Tree::build(&cell_prefix(base), n, |j| { let c = Ctx { j, ..*base }; leaf(&c, &head(&c, &secret(key, &c))) })
}

// ---------------------------------------------------------------------------------------------------------------
// Canonical actions τ (paper Section 4.2): everything the executed effect depends on is inside τ.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Meta { pub pubkey: [u8; 32], pub is_signer: bool, pub is_writable: bool }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Move lamports out of the account to `to`.
    Transfer { to: [u8; 32], lamports: u64 },
    /// Call `program` with exactly these accounts and data; the account's PDA signs.
    Invoke { program: [u8; 32], metas: Vec<Meta>, data: Vec<u8> },
    /// Install new main and recovery roots and start a new epoch (the only kind allowed in recovery).
    Rotate { main_root: Digest, rec_root: Digest },
    /// Do nothing (tests, liveness probes).
    Noop,
    /// Several actions under one reveal (no nesting, no Rotate inside), so one commit and reveal pays for all of them.
    Batch(Vec<Kind>),
    /// Pay `lamports` from the account to whichever account the submitter places at this position: a relayer tip.
    /// The amount is bound by the commitment; the recipient deliberately is not.
    Tip { lamports: u64 },
    /// Grant a short-lived ed25519 session key a lamport budget for fast, single-transaction transfers.
    /// The hash-only key stays the master: it can revoke at any time, and the session expires on its own.
    SessionGrant { key: [u8; 32], expires_slot: u64, cap: u64 },
    /// Revoke the current session key.
    SessionRevoke,
    /// Cancel the held action and any pending heir claim (docs/GUARD.md). A veto by a main-authority key is an action like
    /// any other, committed and revealed under the finality rule, so it never exposes a credential that a withheld copy
    /// could reuse for a different action.
    Veto,
    /// Grant a Falcon-512 (FN-DSA) session key, named by `falcon_key_hash` of its prepared key, a lamport budget.
    /// Unlike an ed25519 session key it cannot be recovered with Shor's algorithm, so the fast path rests on a lattice
    /// assumption while the root, rotation and revocation stay hash-only.
    SessionGrantFalcon { pk_hash: [u8; 32], expires_slot: u64, cap: u64 },
    /// The inner action, on condition that the reveal is alone in its transaction: every other instruction must belong
    /// to the compute budget program (`solo_ok`). Closes atomic sandwiches and sibling-instruction tricks by a relayer,
    /// for owners who ask for it. Top level only, not nested.
    Solo(Box<Kind>),
    /// The inner action, on condition that each listed account's balance changes within its range (docs/GUARD.md
    /// section 3). Top level only; the inner action is not a Rotate or another Bound.
    Bound { expect: Vec<Expect>, inner: Box<Kind> },
    /// Set the account's policy (docs/GUARD.md section 1). `off` removes it. Executes at once only when it tightens.
    SetPolicy { cap: u64, window: u64, hold: u64, d0: u64, allow: Vec<[u8; 32]>, off: bool },
    /// Name up to two veto-only guardians by their hash-chain tips (all zero: none), and the deposit a guardian veto pays.
    SetGuardians { tips: [Digest; 2], deposit: u64 },
    /// Set the duress chain's tip (all zero: none).
    SetDuress { tip: Digest },
    /// Name an heir: the address paid, the heir chain's tip (all zero: none) and the wait after a claim, in slots.
    SetHeir { to: [u8; 32], tip: Digest, wait: u64 },
    /// Give device `d` (0 to 3) its own main-authority track with this root for its cell 0 in the current epoch.
    AddDevice { d: u8, root: Digest },
    /// End device `d`'s track.
    RevokeDevice { d: u8 },
    /// Grant a Winternitz one-time-signature session: `root` is the Merkle root of 2^guard::WOTS_HEIGHT public keys.
    SessionGrantWots { root: [u8; 32], expires_slot: u64, cap: u64 },
}

/// One expected balance change of an outcome-bound action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expect {
    pub account: [u8; 32],
    /// `EXPECT_LAMPORTS` or `EXPECT_TOKEN` (the amount of an SPL token account).
    pub what: u8,
    pub min: i64,
    pub max: i64,
}

pub const EXPECT_LAMPORTS: u8 = 0;
pub const EXPECT_TOKEN: u8 = 1;
/// At most this many expectations in one bound, and this many allow-listed recipients.
pub const MAX_EXPECT: usize = 8;
pub const MAX_ALLOW: usize = 4;

/// The largest transaction the cluster carries, chosen at build time: 4,096 bytes (v1 transactions, live), 8,192 with
/// feature `tx8k` (planned January 2027) or 12,288 with `tx12k` (planned February 2027). A wallet and the program it
/// talks to must be built with the same one, since it sets what decodes.
#[cfg(not(any(feature = "tx8k", feature = "tx12k")))]
pub const TX_LIMIT: usize = 4096;
#[cfg(all(feature = "tx8k", not(feature = "tx12k")))]
pub const TX_LIMIT: usize = 8192;
#[cfg(feature = "tx12k")]
pub const TX_LIMIT: usize = 12288;
/// An action may use half a transaction. The rest carries the credential, the path (16 digests on a mainnet account),
/// the vote witnesses and the accounts: a Jupiter swap's whole reveal measures 3,142 bytes with a 1,279-byte action.
/// A wallet still checks the whole transaction fits before it commits (frccr_engine::swap::reveal_size).
pub const MAX_ACTION_BYTES: usize = TX_LIMIT / 2;
/// Items in a batch: 8 at 4 KB, scaling with the transaction.
pub const MAX_BATCH: usize = 8 * TX_LIMIT / 4096;

/// Encoded Falcon-512 verifying key length (FN-DSA, logn = 9).
pub const FALCON512_PK_LEN: usize = 897;
/// A prepared Falcon-512 key (crates/frccr-fnvrfy `prepare`): h in NTT form times 1/512 as 512 little-endian u16
/// values, then hpk = SHAKE256(pk). The owner's wallet makes it from the public key; a payment carries it.
pub const FALCON512_PREPARED_LEN: usize = 1088;

/// The name under which a vault stores a Falcon session key: 32 bytes of the suite hash of the prepared key, so the
/// program checks a payment's key with two Keccak syscalls and does no decoding.
pub fn falcon_key_hash(prepared: &[u8]) -> [u8; 32] {
    let d = h(b"frccr.v3.falcon-key\0", &[prepared]);
    let mut o = [0u8; 32]; o.copy_from_slice(&d[..32]); o
}

/// The message a Falcon session key signs to move `lamports` to `to`: the suite hash of the fields, all 48 bytes, so
/// two payments share a message only through a collision of the 384-bit suite, and FN-DSA's mu (64 + 2 + 48 bytes)
/// still takes a single Keccak permutation. `seq` is the vault's session counter, which only ever increases (across
/// grants, revocations and rotations), so a signature is good for exactly one transfer.
pub fn falcon_session_msg(program: &[u8; 32], label: &[u8; 32], epoch: u32, seq: u64, to: &[u8; 32], lamports: u64) -> Digest {
    h(b"frccr.v3.falcon-session\0", &[program, label, &epoch.to_le_bytes(), &seq.to_le_bytes(), to, &lamports.to_le_bytes()])
}

impl Kind {
    /// The canonical encoding of this kind, the bytes that follow an action's header (hosts pass these to the wallet).
    pub fn encode(&self) -> Vec<u8> { let mut b = Vec::new(); encode_kind(self, &mut b); b }
}

/// The canonical encoding of a kind alone (as it sits inside an action).
pub fn encode_kind(k: &Kind, b: &mut Vec<u8>) {
    match k {
        Kind::Transfer { to, lamports } => { b.push(0); b.extend_from_slice(to); b.extend_from_slice(&lamports.to_le_bytes()); }
        Kind::Invoke { program, metas, data } => {
            b.push(1); b.extend_from_slice(program);
            b.extend_from_slice(&(metas.len() as u16).to_le_bytes());
            for m in metas { b.extend_from_slice(&m.pubkey); b.push(m.is_signer as u8); b.push(m.is_writable as u8); }
            b.extend_from_slice(&(data.len() as u16).to_le_bytes());
            b.extend_from_slice(data);
        }
        Kind::Rotate { main_root, rec_root } => { b.push(2); b.extend_from_slice(main_root); b.extend_from_slice(rec_root); }
        Kind::Noop => b.push(3),
        Kind::Batch(items) => { b.push(4); b.push(items.len() as u8); for it in items { encode_kind(it, b); } }
        Kind::Tip { lamports } => { b.push(5); b.extend_from_slice(&lamports.to_le_bytes()); }
        Kind::SessionGrant { key, expires_slot, cap } => {
            b.push(6); b.extend_from_slice(key); b.extend_from_slice(&expires_slot.to_le_bytes()); b.extend_from_slice(&cap.to_le_bytes());
        }
        Kind::SessionRevoke => b.push(7),
        Kind::Veto => b.push(18),
        Kind::SessionGrantFalcon { pk_hash, expires_slot, cap } => {
            b.push(8); b.extend_from_slice(pk_hash); b.extend_from_slice(&expires_slot.to_le_bytes()); b.extend_from_slice(&cap.to_le_bytes());
        }
        Kind::Solo(inner) => { b.push(9); encode_kind(inner, b); }
        Kind::Bound { expect, inner } => {
            b.push(10); b.push(expect.len() as u8);
            for e in expect { b.extend_from_slice(&e.account); b.push(e.what); b.extend_from_slice(&e.min.to_le_bytes()); b.extend_from_slice(&e.max.to_le_bytes()); }
            encode_kind(inner, b);
        }
        Kind::SetPolicy { cap, window, hold, d0, allow, off } => {
            b.push(11);
            for x in [cap, window, hold, d0] { b.extend_from_slice(&x.to_le_bytes()); }
            b.push(allow.len() as u8); for a in allow { b.extend_from_slice(a); }
            b.push(*off as u8);
        }
        Kind::SetGuardians { tips, deposit } => { b.push(12); b.extend_from_slice(&tips[0]); b.extend_from_slice(&tips[1]); b.extend_from_slice(&deposit.to_le_bytes()); }
        Kind::SetDuress { tip } => { b.push(13); b.extend_from_slice(tip); }
        Kind::SetHeir { to, tip, wait } => { b.push(14); b.extend_from_slice(to); b.extend_from_slice(tip); b.extend_from_slice(&wait.to_le_bytes()); }
        Kind::AddDevice { d, root } => { b.push(15); b.push(*d); b.extend_from_slice(root); }
        Kind::RevokeDevice { d } => { b.push(16); b.push(*d); }
        Kind::SessionGrantWots { root, expires_slot, cap } => {
            b.push(17); b.extend_from_slice(root); b.extend_from_slice(&expires_slot.to_le_bytes()); b.extend_from_slice(&cap.to_le_bytes());
        }
    }
}

fn decode_kind(r: &mut R, top: bool) -> Result<Kind, DecodeError> {
    let u64r = |r: &mut R| -> Result<u64, DecodeError> { Ok(u64::from_le_bytes(r.take(8)?.try_into().unwrap())) };
    Ok(match r.take(1)?[0] {
        0 => Kind::Transfer { to: r.arr32()?, lamports: u64r(r)? },
        1 => {
            let program = r.arr32()?;
            let n = u16::from_le_bytes(r.take(2)?.try_into().unwrap()) as usize;
            let mut metas = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                let pubkey = r.arr32()?;
                let s = r.take(1)?[0]; let w = r.take(1)?[0];
                if s > 1 || w > 1 { return Err(DecodeError::Kind); }
                metas.push(Meta { pubkey, is_signer: s == 1, is_writable: w == 1 });
            }
            let dl = u16::from_le_bytes(r.take(2)?.try_into().unwrap()) as usize;
            Kind::Invoke { program, metas, data: r.take(dl)?.to_vec() }
        }
        2 if top => Kind::Rotate { main_root: r.take(N)?.try_into().unwrap(), rec_root: r.take(N)?.try_into().unwrap() },
        3 => Kind::Noop,
        4 if top => {
            let n = r.take(1)?[0] as usize;
            if n == 0 || n > MAX_BATCH { return Err(DecodeError::Kind); }
            let mut items = Vec::with_capacity(n);
            for _ in 0..n { items.push(decode_kind(r, false)?); }
            Kind::Batch(items)
        }
        5 => Kind::Tip { lamports: u64r(r)? },
        6 => Kind::SessionGrant { key: r.arr32()?, expires_slot: u64r(r)?, cap: u64r(r)? },
        7 => Kind::SessionRevoke,
        18 => Kind::Veto,
        8 => Kind::SessionGrantFalcon { pk_hash: r.arr32()?, expires_slot: u64r(r)?, cap: u64r(r)? },
        9 if top => match decode_kind(r, true)? {
            // one wrapping order only: Bound { inner: Solo(..) }, never Solo(Bound { .. })
            Kind::Solo(_) | Kind::Bound { .. } => return Err(DecodeError::Kind),
            k => Kind::Solo(Box::new(k)),
        },
        10 if top => {
            let n = r.take(1)?[0] as usize;
            if n == 0 || n > MAX_EXPECT { return Err(DecodeError::Kind); }
            let mut expect = Vec::with_capacity(n);
            for _ in 0..n {
                let account = r.arr32()?;
                let what = r.take(1)?[0];
                let min = u64r(r)? as i64; let max = u64r(r)? as i64;
                if what > EXPECT_TOKEN || min > max { return Err(DecodeError::Kind); }
                expect.push(Expect { account, what, min, max });
            }
            match decode_kind(r, true)? {
                Kind::Rotate { .. } | Kind::Bound { .. } => return Err(DecodeError::Kind),
                k => Kind::Bound { expect, inner: Box::new(k) },
            }
        }
        11 => {
            let (cap, window, hold, d0) = (u64r(r)?, u64r(r)?, u64r(r)?, u64r(r)?);
            let n = r.take(1)?[0] as usize;
            if n > MAX_ALLOW { return Err(DecodeError::Kind); }
            let mut allow = Vec::with_capacity(n);
            for _ in 0..n { allow.push(r.arr32()?); }
            let off = match r.take(1)?[0] { 0 => false, 1 => true, _ => return Err(DecodeError::Kind) };
            // a policy must be one the program can enforce: a window and a hold of at least one slot
            // and one that ends: a hold that never matured would let a stolen key freeze the account by tightening
            if !off && (window == 0 || hold == 0 || window > guard::MAX_SLOTS || hold > guard::MAX_SLOTS) { return Err(DecodeError::Kind); }
            Kind::SetPolicy { cap, window, hold, d0, allow, off }
        }
        12 => Kind::SetGuardians { tips: [r.take(N)?.try_into().unwrap(), r.take(N)?.try_into().unwrap()], deposit: u64r(r)? },
        13 => Kind::SetDuress { tip: r.take(N)?.try_into().unwrap() },
        14 => Kind::SetHeir { to: r.arr32()?, tip: r.take(N)?.try_into().unwrap(), wait: u64r(r)? },
        15 => { let d = r.take(1)?[0]; if d as usize >= guard::DEVICES { return Err(DecodeError::Kind); } Kind::AddDevice { d, root: r.take(N)?.try_into().unwrap() } }
        16 => { let d = r.take(1)?[0]; if d as usize >= guard::DEVICES { return Err(DecodeError::Kind); } Kind::RevokeDevice { d } }
        17 => Kind::SessionGrantWots { root: r.arr32()?, expires_slot: u64r(r)?, cap: u64r(r)? },
        _ => return Err(DecodeError::Kind),
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub cluster: [u8; 32],
    pub program: [u8; 32],
    pub label: [u8; 32],
    pub epoch: u32,
    pub track: u8,
    pub i: u64,
    pub request_id: [u8; 16],
    pub next_root: Digest, // root of cell i+1 on the same track
    pub kind: Kind,
}

#[derive(Debug, PartialEq, Eq)]
pub enum DecodeError { Short, Tag, Kind, Trailing, TooLong }

impl Action {
    pub fn encode(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(256);
        b.extend_from_slice(TAG_ACTION);
        b.extend_from_slice(&self.cluster);
        b.extend_from_slice(&self.program);
        b.extend_from_slice(&self.label);
        b.extend_from_slice(&self.epoch.to_le_bytes());
        b.push(self.track);
        b.extend_from_slice(&self.i.to_le_bytes());
        b.extend_from_slice(&self.request_id);
        b.extend_from_slice(&self.next_root);
        encode_kind(&self.kind, &mut b);
        b
    }

    pub fn decode(x: &[u8]) -> Result<Action, DecodeError> {
        if x.len() > MAX_ACTION_BYTES { return Err(DecodeError::TooLong); }
        let mut r = R { x, p: 0 };
        if r.take(TAG_ACTION.len())? != TAG_ACTION { return Err(DecodeError::Tag); }
        let cluster = r.arr32()?; let program = r.arr32()?; let label = r.arr32()?;
        let epoch = u32::from_le_bytes(r.take(4)?.try_into().unwrap());
        let track = r.take(1)?[0];
        let i = u64::from_le_bytes(r.take(8)?.try_into().unwrap());
        let request_id: [u8; 16] = r.take(16)?.try_into().unwrap();
        let next_root: Digest = r.take(N)?.try_into().unwrap();
        let kind = decode_kind(&mut r, true)?;
        if r.p != x.len() { return Err(DecodeError::Trailing); }
        Ok(Action { cluster, program, label, epoch, track, i, request_id, next_root, kind })
    }
}

struct R<'a> { x: &'a [u8], p: usize }
impl<'a> R<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        if self.p + n > self.x.len() { return Err(DecodeError::Short); }
        let s = &self.x[self.p..self.p + n]; self.p += n; Ok(s)
    }
    fn arr32(&mut self) -> Result<[u8; 32], DecodeError> { Ok(self.take(32)?.try_into().unwrap()) }
}

/// The commitment c = H_1(Enc(commit; ctx_{i,j}, τ, s_{i,j})) (paper Section 4.1). τ is length-prefixed. There is no
/// separate opening randomness, so commitments are deterministic, which a wallet with no state needs.
pub fn commitment(ctx: &Ctx, action_bytes: &[u8], s: &Digest) -> Digest {
    h(TAG_COMMIT, &[&ctx.encode(), &(action_bytes.len() as u32).to_le_bytes(), action_bytes, s])
}

/// Owner keys are 384 bits, so the key-derivation term of the security bound matches the hash terms
/// (FR-CCR paper, Section 5.5: U Q^2 / 2^kappa). Defined here, below everything the program uses, so the deployed
/// program's bytes (which embed source line numbers in panic messages) do not change.
/// The owner key: 512 bits, so the key term of the checked bound (U * 4Q / 2^(KEY_BITS/2)) sits below the hash terms.
pub const KEY_LEN: usize = 64;
pub type Key = [u8; KEY_LEN];

#[cfg(test)]
mod tests {
    #[test]
    fn seed_keys_vector() {
        // the same vector is checked in client/test-seed.mjs: the Rust and JavaScript cores must agree byte for byte
        let (m, r) = super::seed_keys(&[0x11; 32]);
        let hx = |k: &[u8]| k.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(hx(&m), "b4d54434fd1347b38ebb3dd69a97bd192313920213b17877892461db861675653edf374350c0f4d07e80a49b58f520228553fd991e57593ab35d53806204e10d");
        assert_ne!(m, r);
    }

    use super::*;

    fn params() -> Params {
        Params { cluster: [7; 32], a_log2: 4, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 }
    }
    fn base(track: u8, i: u64) -> Ctx {
        let p = params();
        Ctx { params_hash: p.hash(), cluster: p.cluster, program: [9; 32], label: label(&[1; KEY_LEN]), epoch: 0, track, i, j: 0 }
    }

    #[test]
    fn every_path_proves_the_root() {
        let key = [1u8; KEY_LEN];
        let b = base(TRACK_MAIN, 3);
        let lv = build_tree(&key, &b, 4);
        let r = root(&lv);
        for j in 0..16u32 {
            let c = Ctx { j, ..b };
            let s = secret(&key, &c);
            assert_eq!(root_from_path(&c, &head(&c, &s), &path(&lv, j)), r);
        }
    }

    #[test]
    fn a_credential_does_not_verify_at_another_attempt_cell_track_or_epoch() {
        let key = [1u8; KEY_LEN];
        let b = base(TRACK_MAIN, 3);
        let lv = build_tree(&key, &b, 4);
        let r = root(&lv);
        let c0 = Ctx { j: 0, ..b };
        let s0 = secret(&key, &c0);
        // the attempt-0 secret presented for attempt 1, with attempt 1's path
        let c1 = Ctx { j: 1, ..b };
        assert_ne!(root_from_path(&c1, &head(&c1, &s0), &path(&lv, 1)), r);
        // same secret, other cell / track / epoch contexts derive different heads
        for c in [Ctx { i: 4, ..c0 }, Ctx { track: TRACK_RECOVERY, ..c0 }, Ctx { epoch: 1, ..c0 }] {
            assert_ne!(head(&c, &s0), head(&c0, &s0));
        }
    }

    #[test]
    fn actions_round_trip_and_reject_malformed() {
        let a = Action {
            cluster: [7; 32], program: [9; 32], label: [3; 32], epoch: 2, track: 0, i: 5, request_id: [4; 16],
            next_root: [8; N],
            kind: Kind::Invoke { program: [5; 32], metas: vec![Meta { pubkey: [6; 32], is_signer: false, is_writable: true }], data: vec![1, 2, 3] },
        };
        let e = a.encode();
        assert_eq!(Action::decode(&e).unwrap(), a);
        let mut t = e.clone(); t.push(0);
        assert_eq!(Action::decode(&t), Err(DecodeError::Trailing));
        assert_eq!(Action::decode(&e[..e.len() - 1]), Err(DecodeError::Short));
        let mut k = e.clone(); k[TAG_ACTION.len() + 96 + 4 + 1 + 8 + 16 + N] = 19; // the first unassigned tag
        assert_eq!(Action::decode(&k), Err(DecodeError::Kind));
    }

    #[test]
    fn guard_kinds_round_trip_and_are_restricted() {
        let base = |kind| Action { cluster: [7; 32], program: [9; 32], label: [3; 32], epoch: 2, track: 0, i: 5,
                                   request_id: [4; 16], next_root: [8; N], kind };
        let inv = Kind::Invoke { program: [5; 32], metas: vec![], data: vec![1] };
        let ok = [
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: EXPECT_LAMPORTS, min: -5, max: 3 },
                                        Expect { account: [2; 32], what: EXPECT_TOKEN, min: 10, max: 10 }], inner: Box::new(inv.clone()) },
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: EXPECT_LAMPORTS, min: -5, max: 3 }], inner: Box::new(Kind::Solo(Box::new(inv.clone()))) },
            Kind::SetPolicy { cap: 1, window: 2, hold: 3, d0: 4, allow: vec![[1; 32], [2; 32]], off: false },
            Kind::SetPolicy { cap: 0, window: 0, hold: 0, d0: 0, allow: vec![], off: true },
            Kind::SetGuardians { tips: [[1; N], [0; N]], deposit: 9 },
            Kind::SetDuress { tip: [2; N] },
            Kind::SetHeir { to: [3; 32], tip: [4; N], wait: 100 },
            Kind::AddDevice { d: 3, root: [5; N] },
            Kind::RevokeDevice { d: 0 },
            Kind::SessionGrantWots { root: [6; 32], expires_slot: 7, cap: 8 },
            Kind::Batch(vec![Kind::SetDuress { tip: [2; N] }, Kind::RevokeDevice { d: 1 }]),
        ];
        for k in ok { let a = base(k); assert_eq!(Action::decode(&a.encode()).unwrap(), a); }
        let bad = [
            Kind::Bound { expect: vec![], inner: Box::new(inv.clone()) },
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: 2, min: 0, max: 0 }], inner: Box::new(inv.clone()) },
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: 5, max: 4 }], inner: Box::new(inv.clone()) },
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: 0, max: 0 }], inner: Box::new(Kind::Rotate { main_root: [0; N], rec_root: [0; N] }) },
            Kind::SetPolicy { cap: 1, window: 0, hold: 3, d0: 0, allow: vec![], off: false },
            Kind::SetPolicy { cap: 1, window: 2, hold: 3, d0: 0, allow: vec![[1; 32]; 5], off: false },
            Kind::SetPolicy { cap: 1, window: 2, hold: guard::MAX_SLOTS + 1, d0: 0, allow: vec![], off: false },
            Kind::Solo(Box::new(Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: 0, max: 0 }], inner: Box::new(Kind::Noop) })),
            Kind::AddDevice { d: 4, root: [5; N] },
            Kind::RevokeDevice { d: 9 },
            Kind::Batch(vec![Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: 0, max: 0 }], inner: Box::new(Kind::Noop) }]),
            // a bound is top level only: never inside another bound, directly or under its Solo (proofs/ec/Bound.ec)
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: 0, max: 0 }],
                          inner: Box::new(Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: -9, max: 0 }], inner: Box::new(inv.clone()) }) },
            Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: 0, max: 0 }],
                          inner: Box::new(Kind::Solo(Box::new(Kind::Bound { expect: vec![Expect { account: [1; 32], what: 0, min: -9, max: 0 }], inner: Box::new(inv.clone()) }))) },
        ];
        for k in bad { assert_eq!(Action::decode(&base(k).encode()), Err(DecodeError::Kind)); }
    }

    #[test]
    fn new_kinds_round_trip_and_batches_are_restricted() {
        let base = Action { cluster: [7; 32], program: [9; 32], label: [3; 32], epoch: 0, track: 0, i: 1, request_id: [4; 16],
            next_root: [8; N], kind: Kind::Noop };
        let kinds = vec![
            Kind::Batch(vec![Kind::Transfer { to: [1; 32], lamports: 5 }, Kind::Tip { lamports: 7 },
                             Kind::SessionGrant { key: [2; 32], expires_slot: 99, cap: 1000 }, Kind::SessionRevoke]),
            Kind::Tip { lamports: 1 }, Kind::SessionRevoke, Kind::Veto,
            Kind::SessionGrantFalcon { pk_hash: [3; 32], expires_slot: 7, cap: 5 },
        ];
        for k in kinds {
            let a = Action { kind: k, ..base.clone() };
            assert_eq!(Action::decode(&a.encode()).unwrap(), a);
        }
        // no Rotate or nested Batch inside a batch, and no empty or oversized batch
        let inner_rotate = Action { kind: Kind::Batch(vec![Kind::Rotate { main_root: [0; N], rec_root: [0; N] }]), ..base.clone() };
        assert_eq!(Action::decode(&inner_rotate.encode()), Err(DecodeError::Kind));
        let nested = Action { kind: Kind::Batch(vec![Kind::Batch(vec![Kind::Noop])]), ..base.clone() };
        assert_eq!(Action::decode(&nested.encode()), Err(DecodeError::Kind));
        let empty = Action { kind: Kind::Batch(vec![]), ..base.clone() };
        assert_eq!(Action::decode(&empty.encode()), Err(DecodeError::Kind));
        let big = Action { kind: Kind::Batch(vec![Kind::Noop; MAX_BATCH + 1]), ..base.clone() };
        assert_eq!(Action::decode(&big.encode()), Err(DecodeError::Kind));
        // the limits follow the transaction size (TX_LIMIT): a full batch of transfers fits, an action over the cap does not
        let full = Action { kind: Kind::Batch((0..MAX_BATCH).map(|k| Kind::Transfer { to: [k as u8; 32], lamports: k as u64 }).collect()), ..base.clone() };
        assert!(full.encode().len() <= MAX_ACTION_BYTES);
        assert_eq!(Action::decode(&full.encode()).unwrap(), full);
        let fill = |n: usize| Action { kind: Kind::Invoke { program: [5; 32], metas: vec![], data: vec![1; n] }, ..base.clone() };
        let room = MAX_ACTION_BYTES - fill(0).encode().len();
        assert!(Action::decode(&fill(room).encode()).is_ok());
        assert_eq!(Action::decode(&fill(room + 1).encode()), Err(DecodeError::TooLong));
        assert_eq!(MAX_BATCH * 4096, 8 * TX_LIMIT);
    }

    #[test]
    fn different_actions_give_different_commitments() {
        let key = [1u8; KEY_LEN];
        let c = base(TRACK_MAIN, 0);
        let s = secret(&key, &c);
        let mk = |lamports| Action { cluster: c.cluster, program: c.program, label: c.label, epoch: 0, track: 0, i: 0,
            request_id: [0; 16], next_root: [0; N], kind: Kind::Transfer { to: [2; 32], lamports } }.encode();
        assert_ne!(commitment(&c, &mk(1), &s), commitment(&c, &mk(2), &s));
    }

    #[test]
    fn deposit_schedule() {
        let p = params();
        assert_eq!(p.deposit(0), 1_000_000);
        assert_eq!(p.deposit(255), 1_000_000);
        assert_eq!(p.deposit(256), 2_000_000);
        assert_eq!(p.deposit(10 * 256), 1_024_000_000);
        assert_eq!(p.deposit(60_000), 1_024_000_000); // capped
    }
}

#[cfg(test)]
mod bench {
    /// cargo test --release -p frccr-core bench_tree -- --ignored --nocapture
    #[test]
    #[ignore]
    fn bench_tree() {
        let key = [1u8; super::KEY_LEN];
        let p = super::Params { cluster: [7; 32], a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
        let c = super::Ctx { params_hash: p.hash(), cluster: p.cluster, program: [9; 32], label: [3; 32], epoch: 0, track: 0, i: 0, j: 0 };
        let t = std::time::Instant::now();
        let lv = super::build_tree(&key, &c, 16);
        println!("BENCH native Rust, 2^16 attempts: {:?} (root {:02x}{:02x}..)", t.elapsed(), lv[16][0][0], lv[16][0][1]);
    }
}

/// Allocation-free forms of what an on-chain verifier computes, for programs where every allocation and copy is paid
/// in compute (`programs/frccr-fast`). Each returns exactly the bytes of its counterpart above; `same_bytes` below
/// checks that on every function. They sit at the end of the file so the programs built from the functions above keep
/// their bytes.
pub mod flat {
    use super::{Ctx, Digest, N, TAG_COMMIT, TAG_CTX, TAG_HEAD, TAG_LEAF, TAG_NODE, TAG_PARAMS};

    /// Longest role tag plus its domain byte.
    const TAG_MAX: usize = 24;
    /// The encoded context: `Ctx::encode`, on the stack.
    pub const CTX_LEN: usize = TAG_CTX.len() + N + 32 * 3 + 4 + 1 + 8 + 4;
    const CELL_AT: usize = TAG_CTX.len() + N + 32 * 2; // label, epoch, track, i: the cell prefix, in place
    const CELL_LEN: usize = 32 + 4 + 1 + 8;

    /// `super::h`: the domain byte and the tag go to the syscall as one slice, which the syscall prices once.
    #[inline]
    pub fn h(tag: &[u8], parts: &[&[u8]]) -> Digest {
        let (mut t0, mut t1) = ([0u8; TAG_MAX], [1u8; TAG_MAX]);
        t0[1..1 + tag.len()].copy_from_slice(tag);
        t1[1..1 + tag.len()].copy_from_slice(tag);
        let mut v: [&[u8]; 8] = [&[]; 8];
        let n = parts.len() + 1;
        v[1..n].copy_from_slice(parts);
        v[0] = &t0[..1 + tag.len()];
        let a = solana_keccak_hasher::hashv(&v[..n]).to_bytes();
        v[0] = &t1[..1 + tag.len()];
        let b = solana_keccak_hasher::hashv(&v[..n]).to_bytes();
        let mut out = [0u8; N];
        out[..32].copy_from_slice(&a);
        out[32..].copy_from_slice(&b[..16]);
        out
    }

    /// `Params::hash`, from the 55 encoded bytes (the layout a vault stores them in).
    pub fn params_hash(encoded: &[u8]) -> Digest { h(TAG_PARAMS, &[encoded]) }

    /// A context encoded once; the head, the leaf, every node and the commitment read from it.
    pub struct CtxBytes { b: [u8; CTX_LEN], j: u32 }

    impl CtxBytes {
        pub fn new(c: &Ctx) -> Self {
            let mut b = [0u8; CTX_LEN];
            let mut p = 0;
            for x in [TAG_CTX, &c.params_hash, &c.cluster, &c.program, &c.label, &c.epoch.to_le_bytes(), &[c.track],
                      &c.i.to_le_bytes(), &c.j.to_le_bytes()] {
                b[p..p + x.len()].copy_from_slice(x);
                p += x.len();
            }
            CtxBytes { b, j: c.j }
        }
        pub fn bytes(&self) -> &[u8] { &self.b }
        fn cell(&self) -> &[u8] { &self.b[CELL_AT..CELL_AT + CELL_LEN] }
    }

    /// `super::head`.
    pub fn head(cx: &CtxBytes, s: &Digest) -> Digest { h(TAG_HEAD, &[&cx.b, s]) }

    /// `super::root_from_path`.
    pub fn root_from_path(cx: &CtxBytes, hd: &Digest, path: &[Digest]) -> Digest {
        let cell = cx.cell();
        let mut acc = h(TAG_LEAF, &[cell, &cx.j.to_le_bytes(), hd]);
        let mut idx = cx.j;
        for (lvl, sib) in path.iter().enumerate() {
            let parent = idx >> 1;
            let (l, r) = if idx & 1 == 0 { (&acc, sib) } else { (sib, &acc) };
            acc = h(TAG_NODE, &[cell, &[lvl as u8], &parent.to_le_bytes(), l, r]);
            idx = parent;
        }
        acc
    }

    /// `super::banded_root_from_path`, reading the cell prefix in place.
    pub fn banded_root_from_path(cx: &CtxBytes, hd: &Digest, path: &[Digest], n: u8) -> Option<Digest> {
        let cell = cx.cell();
        super::banded::root_from_path(cell, cx.j, &h(TAG_LEAF, &[cell, &cx.j.to_le_bytes(), hd]), path, n)
    }

    /// `super::commitment`.
    pub fn commitment(cx: &CtxBytes, action_bytes: &[u8], s: &Digest) -> Digest {
        h(TAG_COMMIT, &[&cx.b, &(action_bytes.len() as u32).to_le_bytes(), action_bytes, s])
    }

    #[cfg(test)]
    mod same_bytes {
        use super::super::*;

        #[test]
        fn every_flat_function_returns_its_counterparts_bytes() {
            let p = Params { cluster: [7; 32], a_log2: 6, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 };
            assert_eq!(flat::params_hash(&p.encode()), p.hash());
            let key = [3u8; KEY_LEN];
            for (track, i, epoch) in [(TRACK_MAIN, 0u64, 0u32), (TRACK_RECOVERY, 7, 2), (TRACK_MAIN, u64::MAX, u32::MAX)] {
                let base = Ctx { params_hash: p.hash(), cluster: p.cluster, program: [9; 32], label: label(&key), epoch, track, i, j: 0 };
                let lv = build_tree(&key, &base, p.a_log2);
                for j in [0u32, 1, 2, 37, 62, 63] {
                    let c = Ctx { j, ..base };
                    let cx = flat::CtxBytes::new(&c);
                    assert_eq!(cx.bytes(), &c.encode()[..]);
                    let s = secret(&key, &c);
                    let hd = head(&c, &s);
                    assert_eq!(flat::head(&cx, &s), hd);
                    assert_eq!(flat::root_from_path(&cx, &hd, &path(&lv, j)), root_from_path(&c, &hd, &path(&lv, j)));
                    for action in [&[][..], &[0x5a; 1][..], &[0xa5; 300][..]] {
                        assert_eq!(flat::commitment(&cx, action, &s), commitment(&c, action, &s));
                    }
                }
            }
            for tag in [TAG_SECRET, TAG_HEAD, TAG_LEAF, TAG_NODE, TAG_COMMIT, TAG_CTX, TAG_ACTION, TAG_LABEL, TAG_PARAMS, b"frccr.v2.receipt\0"] {
                assert!(tag.len() < 24);
                assert_eq!(flat::h(tag, &[b"x", &[]]), h(tag, &[b"x", &[]]));
            }
        }
    }
}

/// The compute budget program's address.
pub const COMPUTE_BUDGET: [u8; 32] = [3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231, 188, 140, 229, 187,
    197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0];

/// The instructions sysvar's address (Sysvar1nstructions1111111111111111111111111).
pub const INSTRUCTIONS_SYSVAR: [u8; 32] = [0x06, 0xa7, 0xd5, 0x17, 0x18, 0x7b, 0xd1, 0x66, 0x35, 0xda, 0xd4, 0x04, 0x55, 0xfd, 0xc2,
    0xc0, 0xc1, 0x24, 0xc6, 0x8f, 0x21, 0x56, 0x75, 0xa5, 0xdb, 0xba, 0xcb, 0x5f, 0x08, 0x00, 0x00, 0x00];

/// `Kind::Solo`'s condition, read from the instructions sysvar's bytes: exactly one instruction of `program` (the
/// reveal) and nothing else but compute budget instructions. Layout: `u16` count, `u16` offsets, then per instruction
/// `u16` account count, 33 bytes per account, the 32-byte program id. Any malformed input is a refusal.
pub fn solo_ok(sysvar: &[u8], program: &[u8; 32]) -> bool {
    let u16at = |o: usize| -> Option<usize> { Some(u16::from_le_bytes(sysvar.get(o..o + 2)?.try_into().ok()?) as usize) };
    let Some(n) = u16at(0) else { return false };
    let mut ours = 0usize;
    for k in 0..n {
        let Some(off) = u16at(2 + 2 * k) else { return false };
        let Some(na) = u16at(off) else { return false };
        let at = off + 2 + 33 * na;
        let Some(id) = sysvar.get(at..at + 32) else { return false };
        if id == program { ours += 1; } else if id != COMPUTE_BUDGET { return false; }
    }
    ours == 1
}

#[cfg(test)]
mod solo {
    use super::*;
    fn sysvar(ids: &[[u8; 32]]) -> Vec<u8> {
        let mut head = (ids.len() as u16).to_le_bytes().to_vec();
        let mut body = Vec::new();
        let base = 2 + 2 * ids.len();
        for id in ids {
            head.extend_from_slice(&((base + body.len()) as u16).to_le_bytes());
            body.extend_from_slice(&1u16.to_le_bytes()); body.extend_from_slice(&[0u8; 33]);
            body.extend_from_slice(id); body.extend_from_slice(&0u16.to_le_bytes());
        }
        head.extend(body); head.extend_from_slice(&0u16.to_le_bytes()); head
    }
    #[test]
    fn alone_with_compute_budget_only() {
        let p = [7u8; 32];
        assert!(solo_ok(&sysvar(&[p]), &p));
        assert!(solo_ok(&sysvar(&[COMPUTE_BUDGET, p, COMPUTE_BUDGET]), &p));
        assert!(!solo_ok(&sysvar(&[p, [9u8; 32]]), &p));
        assert!(!solo_ok(&sysvar(&[p, p]), &p));
        assert!(!solo_ok(&sysvar(&[COMPUTE_BUDGET]), &p));
        assert!(!solo_ok(&[1, 0], &p));
    }
    #[test]
    fn solo_round_trips_top_level_only() {
        let k = Kind::Solo(Box::new(Kind::Transfer { to: [1; 32], lamports: 5 }));
        let mut b = Vec::new(); encode_kind(&k, &mut b);
        assert_eq!(decode_kind(&mut R { x: &b, p: 0 }, true).unwrap(), k);
        assert!(decode_kind(&mut R { x: &b, p: 0 }, false).is_err());
        let mut nested = Vec::new(); encode_kind(&Kind::Solo(Box::new(k)), &mut nested);
        assert!(decode_kind(&mut R { x: &nested, p: 0 }, true).is_err());
    }
}

#[cfg(test)]
mod banded_tests {
    use super::*;

    fn base(n_cell: u64) -> Ctx {
        let p = Params { cluster: [7; 32], a_log2: SHAPE_BANDED | 6, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 };
        Ctx { params_hash: p.hash(), cluster: [7; 32], program: [9; 32], label: [5; 32], epoch: 1, track: TRACK_MAIN, i: n_cell, j: 0 }
    }

    #[test]
    fn slots_and_lengths_follow_the_spec_table() {
        assert_eq!(slot(0, 16), Some(Slot::Band { b: 0, k: 0 }));
        assert_eq!(slot(1, 16), Some(Slot::Band { b: 1, k: 0 }));
        assert_eq!(slot(2, 16), Some(Slot::Band { b: 1, k: 1 }));
        assert_eq!(slot(3, 16), Some(Slot::Band { b: 2, k: 0 }));
        assert_eq!(slot(65_534, 16), Some(Slot::Band { b: 15, k: 32_767 }));
        assert_eq!(slot(65_535, 16), Some(Slot::Tail));
        assert_eq!(slot(65_536, 16), None);
        assert_eq!(slot(0, 0), None);
        // the largest height works at both ends, and one more does not
        assert_eq!(slot(0, MAX_HEIGHT), Some(Slot::Band { b: 0, k: 0 }));
        assert_eq!(slot((1u32 << MAX_HEIGHT) - 1, MAX_HEIGHT), Some(Slot::Tail));
        assert_eq!(slot((1u32 << MAX_HEIGHT) - 2, MAX_HEIGHT), Some(Slot::Band { b: MAX_HEIGHT - 1, k: (1u32 << (MAX_HEIGHT - 1)) - 1 }));
        assert!(banded::Tree::build(&[0; 45], 0, |_| [0; N]).is_none());
        assert!(banded::Tree::build(&[0; 45], MAX_HEIGHT + 1, |_| [0; N]).is_none());
        assert_eq!(slot(0, MAX_HEIGHT + 1), None);
        assert_eq!(slot(u32::MAX, MAX_HEIGHT), None);
        let lens: Vec<_> = [0u32, 1, 2, 3, 6, 7, 65_534, 65_535].iter().map(|&j| banded_path_len(j, 16)).collect();
        assert_eq!(lens, [1, 3, 3, 5, 5, 7, 31, 16].map(Some));
        // every band holds 2^b attempts and the tail one more: 2^n in all
        for n in 1..=12u8 {
            let mut per = vec![0u64; usize::from(n) + 1];
            for j in 0..(1u32 << n) {
                match slot(j, n).unwrap() { Slot::Band { b, .. } => per[usize::from(b)] += 1, Slot::Tail => per[usize::from(n)] += 1 }
            }
            for (b, count) in per.iter().take(usize::from(n)).enumerate() { assert_eq!(*count, 1 << b); }
            assert_eq!(per[usize::from(n)], 1);
        }
    }

    #[test]
    fn every_attempt_verifies_in_both_implementations() {
        let key = [3u8; KEY_LEN];
        for n in 1..=8u8 {
            let c0 = base(u64::from(n));
            let t = build_banded(&key, &c0, n).unwrap();
            let r = t.root().unwrap();
            for j in 0..(1u32 << n) {
                let c = Ctx { j, ..c0 };
                let hd = head(&c, &secret(&key, &c));
                let p = t.path(j).unwrap();
                assert_eq!(Some(p.len()), banded_path_len(j, n));
                assert_eq!(banded_root_from_path(&c, &hd, &p, n), Some(r), "n {n} j {j}");
                assert_eq!(flat::banded_root_from_path(&flat::CtxBytes::new(&c), &hd, &p, n), Some(r), "flat n {n} j {j}");
            }
        }
    }

    #[test]
    fn wrong_lengths_attempts_and_bits_all_fail() {
        let key = [4u8; KEY_LEN];
        let n = 5;
        let c0 = base(2);
        let t = build_banded(&key, &c0, n).unwrap();
        let r = t.root().unwrap();
        for j in [0u32, 1, 2, 5, 14, 30, 31] {
            let c = Ctx { j, ..c0 };
            let hd = head(&c, &secret(&key, &c));
            let p = t.path(j).unwrap();
            // one node more or less is refused outright
            let mut longer = p.clone(); longer.push([0; N]);
            assert_eq!(banded_root_from_path(&c, &hd, &longer, n), None);
            assert_eq!(banded_root_from_path(&c, &hd, &p[..p.len() - 1], n), None);
            // a single flipped bit in any path node, or in the head, misses the root
            for i in 0..p.len() {
                for bit in [0usize, 7, 8 * N - 1] {
                    let mut q = p.clone(); q[i][bit / 8] ^= 1 << (bit % 8);
                    assert_ne!(banded_root_from_path(&c, &hd, &q, n), Some(r));
                }
            }
            let mut hx = hd; hx[N - 1] ^= 1;
            assert_ne!(banded_root_from_path(&c, &hx, &p, n), Some(r));
            // the same path under any other attempt of the same length misses the root
            for j2 in 0..(1u32 << n) {
                if j2 == j || banded_path_len(j2, n) != Some(p.len()) { continue; }
                let c2 = Ctx { j: j2, ..c0 };
                assert_ne!(banded_root_from_path(&c2, &hd, &p, n), Some(r));
            }
        }
    }

    #[test]
    fn banded_and_flat_roots_differ_and_other_cells_miss() {
        let key = [6u8; KEY_LEN];
        let c0 = base(0);
        let banded_root = build_banded(&key, &c0, 6).unwrap().root().unwrap();
        assert_ne!(banded_root, root(&build_tree(&key, &c0, 6)));
        let other = build_banded(&key, &base(1), 6).unwrap().root().unwrap();
        assert_ne!(banded_root, other);
    }

    #[test]
    fn cell_tree_paths_verify_for_both_shapes_and_refuse_out_of_range() {
        let key = [8u8; KEY_LEN];
        for a in [5u8, SHAPE_BANDED | 5] {
            let p = Params { cluster: [7; 32], a_log2: a, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
            let c0 = Ctx { params_hash: p.hash(), ..base(3) };
            let t = CellTree::build(&key, &c0, &p).unwrap();
            let r = t.root().unwrap();
            for j in 0..32u32 {
                let c = Ctx { j, ..c0 };
                let hd = head(&c, &secret(&key, &c));
                let path = t.path(j).unwrap();
                assert_eq!(Some(path.len()), p.path_len(j));
                assert_eq!(proved_root(&p, &c, &hd, &path), Some(r), "a_log2 {a:#x} j {j}");
            }
            assert!(t.path(32).is_none() && t.path(u32::MAX).is_none());
            let c = Ctx { j: 32, ..c0 };
            assert_eq!(proved_root(&p, &c, &[0; N], &t.path(31).unwrap()), None, "an attempt beyond the cell");
        }
        let bad = Params { cluster: [7; 32], a_log2: 0x40 | 5, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
        assert!(CellTree::build(&key, &base(0), &bad).is_none());
    }

    #[test]
    fn shape_bit_is_validated_and_never_shifts() {
        let mut p = Params { cluster: [0; 32], a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
        assert!(p.validate() && !p.banded() && p.attempts() == 1 << 16 && p.path_len(0) == Some(16));
        let flat_hash = p.hash();
        p.a_log2 = SHAPE_BANDED | 16;
        assert!(p.validate() && p.banded() && p.height() == 16 && p.attempts() == 1 << 16);
        assert_eq!(p.path_len(0), Some(1));
        assert_eq!(p.path_len(65_536), None);
        assert_ne!(p.hash(), flat_hash, "the shape is bound into the parameter hash");
        // the strict bit: valid only with a reveal phase of at least STRICT_MIN_DREV, never part of the height
        let mut q = p; q.a_log2 = SHAPE_STRICT | SHAPE_BANDED | 16; q.drev = STRICT_MIN_DREV;
        assert!(q.validate() && q.strict() && q.banded() && q.height() == 16 && q.attempts() == 1 << 16);
        q.drev = STRICT_MIN_DREV - 1;
        assert!(!q.validate(), "strict with a short reveal phase");
        for bad in [SHAPE_BANDED, SHAPE_BANDED | 21, 0x20 | 16, SHAPE_STRICT | 16, SHAPE_BANDED | 0x20 | 16, 0] {
            p.a_log2 = bad;
            assert!(!p.validate(), "a_log2 {bad:#x} must be refused");
        }
    }
}

/// The security.txt block every FR-CCR program carries (the format of github.com/neodyme-labs/solana-security-txt):
/// explorers find it between the markers and show the fields. Each program places it with `#[no_mangle]` in its own
/// binary (programs/frccr, programs/frccr-fast); the text lives here so the two cannot drift.
pub const SECURITY_TXT: &str = concat!(
    "=======BEGIN SECURITY.TXT V1=======\0",
    "name\0", "FR-CCR by Adelos Labs\0",
    "project_url\0", "https://github.com/adeloslabs/frccrprotocol\0",
    "contacts\0", "link:https://github.com/adeloslabs/frccrprotocol/security/advisories/new\0",
    "policy\0", "https://github.com/adeloslabs/frccrprotocol/blob/main/SECURITY.md\0",
    "preferred_languages\0", "en\0",
    "source_code\0", "https://github.com/adeloslabs/frccrprotocol\0",
    "=======END SECURITY.TXT V1=======\0",
);

/// The maker's mark, kept in every program binary.
pub const MAKER: [u8; 20] = *b"Built by Adelos Labs";
