// FR-CCR client: an independent JavaScript implementation of every encoding (checked against the Rust vectors),
// instruction builders for the program, and the stateless wallet (Rules D and D2, multi-provider finalized view).
// Nothing here keeps state that safety depends on: a wallet is its key plus whatever the chain says.

import { sha256 } from '@noble/hashes/sha2';
import { keccak_256 } from '@noble/hashes/sha3';
import { address, getAddressEncoder, getProgramDerivedAddress, AccountRole } from '@solana/kit';

export const N = 48;
const te = new TextEncoder();
const tag = (s) => te.encode(s + '\0');
export const TAGS = {
  secret: tag('frccr.v2.secret'), head: tag('frccr.v2.head'), leaf: tag('frccr.v2.leaf'), node: tag('frccr.v2.node'),
  commit: tag('frccr.v2.commit'), ctx: tag('frccr.v2.ctx'), action: tag('frccr.v2.action'), label: tag('frccr.v2.label'),
  params: tag('frccr.v2.params'), bnode: tag('frccr.v2.bnode'), spine: tag('frccr.v2.spine'),
};
/** Top bit of a_log2: the account's cells use the banded tree (docs/SKEWED-TREE.md). Never shift by a_log2 itself. */
export const SHAPE_BANDED = 0x80, SHAPE_STRICT = 0x40, SHAPE_RESERVED = 0x20, MAX_HEIGHT = 20, STRICT_MIN_DREV = 192;
export const height = (p) => p.a_log2 & 0x1f;
/** Quantum-strict account (docs/QUANTUM-STRICT.md): only Afterglow's checkpoint proves a close before the fallback. */
export const strict = (p) => (p.a_log2 & SHAPE_STRICT) !== 0;
export const banded = (p) => (p.a_log2 & SHAPE_BANDED) !== 0;
export const attempts = (p) => 2 ** height(p);
/** frccr_core::machine::enter_recovery: every way into recovery mode skips the recovery attempt that was current. */
export const enterRecovery = (j, p) => (j + 1 < attempts(p) ? j + 1 : j);
/** frccr_core::machine::bare_spare: a bare recovery reveal at attempt j needs two attempts after it. */
export const bareSpare = (j, p) => j + 2 < attempts(p);
export const TRACK_MAIN = 0, TRACK_RECOVERY = 1;

export const cat = (...xs) => { const n = xs.reduce((a, x) => a + x.length, 0); const o = new Uint8Array(n); let p = 0; for (const x of xs) { o.set(x, p); p += x.length; } return o; };
const u8 = (v) => Uint8Array.of(v);
const u16 = (v) => { const b = new Uint8Array(2); new DataView(b.buffer).setUint16(0, v, true); return b; };
const u32 = (v) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, v, true); return b; };
const u64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b; };
const i64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigInt64(0, BigInt(v), true); return b; };
export const hex = (b) => Buffer.from(b).toString('hex');
export const eq = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);

/** H(tag, parts): Keccak256(0x00||tag||x) || Keccak256(0x01||tag||x)[0..16], 384 bits (Keccak-256, not SHA3-256). */
export function H(t, ...parts) {
  const body = cat(t, ...parts);
  const a = keccak_256(cat(u8(0), body)), b = keccak_256(cat(u8(1), body));
  return cat(a, b.subarray(0, 16));
}

export const encodeParams = (p) => cat(p.cluster, u8(p.a_log2), u8(p.m), u32(p.dcom), u32(p.drev), u64(p.d0), u32(p.g), u8(p.cap));
export const paramsHash = (p) => H(TAGS.params, encodeParams(p));
export const deposit = (p, j) => BigInt(p.d0) * (1n << BigInt(Math.min(Math.floor(j / Math.max(1, p.g)), p.cap)));
export const label = (key) => H(TAGS.label, key).subarray(0, 32);
/** FR-CCR main and recovery keys from an Ed25519 wallet's 32-byte seed (first half of a Solana keypair file). */
// A seed-derived key has at most the seed's 256 bits of entropy; fresh random 64-byte keys are the 512-bit case.
const keyFrom = (t, seed) => cat(H(t, seed, u8(0)), H(t, seed, u8(1)).subarray(0, 16));
export const seedKeys = (seed) => [keyFrom(tag('frccr.v3.seedkey.main'), seed), keyFrom(tag('frccr.v3.seedkey.recovery'), seed)];

export const encodeCtx = (c) => cat(TAGS.ctx, c.paramsHash, c.cluster, c.program, c.label, u32(c.epoch), u8(c.track), u64(c.i), u32(c.j));
export const secret = (key, c) => H(TAGS.secret, key, encodeCtx(c));
export const head = (c, s) => H(TAGS.head, encodeCtx(c), s);
const cellPrefix = (c) => cat(c.label, u32(c.epoch), u8(c.track), u64(c.i));
export const leaf = (c, hd) => H(TAGS.leaf, cellPrefix(c), u32(c.j), hd);
export const node = (cell, level, index, l, r) => H(TAGS.node, cell, u8(level), u32(index), l, r);

export function buildTree(key, base, aLog2) {
  const n = 1 << aLog2, cell = cellPrefix(base);
  const levels = [Array.from({ length: n }, (_, j) => { const c = { ...base, j }; return leaf(c, head(c, secret(key, c))); })];
  for (let lvl = 0; lvl < aLog2; lvl++) {
    const prev = levels[lvl];
    levels.push(Array.from({ length: prev.length / 2 }, (_, k) => node(cell, lvl, k, prev[2 * k], prev[2 * k + 1])));
  }
  return levels;
}
export const pathOf = (levels, j) => { const o = []; let idx = j; for (let l = 0; l < levels.length - 1; l++) { o.push(levels[l][idx ^ 1]); idx >>= 1; } return o; };
export const rootOf = (levels) => levels[levels.length - 1][0];

// The banded tree (docs/SKEWED-TREE.md): band b holds attempts 2^b - 1 .. 2^(b+1) - 2 under a complete tree of
// height b; spine node S_b joins band b's root to S_(b+1); S_n is the last attempt's leaf and S_0 the cell root.
/** Where attempt j sits in a cell of 2^n: { b, k } in band b at index k, { tail: true }, or null. */
export function slot(j, n) {
  if (!Number.isInteger(j) || !Number.isInteger(n) || n < 1 || n > MAX_HEIGHT || j < 0 || j >= 2 ** n) return null;
  if (j === 2 ** n - 1) return { tail: true };
  const b = Math.floor(Math.log2(j + 1));
  // Math.log2 is exact on powers of two, but check the band's bounds rather than trust floating point
  if (j + 1 < 2 ** b || j + 1 >= 2 ** (b + 1)) throw new Error('slot: band arithmetic failed');
  return { b, k: j + 1 - 2 ** b };
}
export const bandedPathLen = (j, n) => { const s = slot(j, n); return s === null ? null : s.tail ? n : 2 * s.b + 1; };
const bnode = (cell, b, level, index, l, r) => H(TAGS.bnode, cell, u8(b), u8(level), u32(index), l, r);
const spineNode = (cell, b, t, s) => H(TAGS.spine, cell, u8(b), t, s);

export function buildBanded(key, base, n) {
  if (slot(0, n) === null) throw new Error('buildBanded: height out of range');
  const cell = cellPrefix(base);
  const leafAt = (j) => { const c = { ...base, j }; return leaf(c, head(c, secret(key, c))); };
  const bands = [];
  for (let b = 0; b < n; b++) {
    const levels = [Array.from({ length: 2 ** b }, (_, k) => leafAt(2 ** b - 1 + k))];
    for (let lvl = 0; lvl < b; lvl++) {
      const prev = levels[lvl];
      levels.push(Array.from({ length: prev.length / 2 }, (_, i) => bnode(cell, b, lvl, i, prev[2 * i], prev[2 * i + 1])));
    }
    bands.push(levels);
  }
  const spine = new Array(n + 1);
  spine[n] = leafAt(2 ** n - 1);
  for (let b = n - 1; b >= 0; b--) spine[b] = spineNode(cell, b, bands[b][b][0], spine[b + 1]);
  return { n, bands, spine };
}
export function bandedPath(t, j) {
  const s = slot(j, t.n);
  if (s === null) throw new Error('bandedPath: attempt out of range');
  const o = [];
  const top = s.tail ? t.n : s.b;
  if (!s.tail) {
    let idx = s.k;
    for (let lvl = 0; lvl < s.b; lvl++) { o.push(t.bands[s.b][lvl][idx ^ 1]); idx >>= 1; }
    o.push(t.spine[s.b + 1]);
  }
  for (let c = top - 1; c >= 0; c--) o.push(t.bands[c][c][0]);
  return o;
}
/** The root a banded path proves, or null if the path length is not exactly bandedPathLen(j, n). */
export function bandedRootFromPath(ctx, hd, path, n) {
  const s = slot(ctx.j, n);
  if (s === null || path.length !== bandedPathLen(ctx.j, n)) return null;
  const cell = cellPrefix(ctx);
  let acc = leaf(ctx, hd), p = 0;
  const top = s.tail ? n : s.b;
  if (!s.tail) {
    let idx = s.k;
    for (let lvl = 0; lvl < s.b; lvl++, p++) {
      const parent = idx >> 1;
      acc = idx & 1 ? bnode(cell, s.b, lvl, parent, path[p], acc) : bnode(cell, s.b, lvl, parent, acc, path[p]);
      idx = parent;
    }
    acc = spineNode(cell, s.b, acc, path[p++]);
  }
  for (let c = top - 1; c >= 0; c--) acc = spineNode(cell, c, path[p++], acc);
  return acc;
}

/** A cell's tree in the account's shape: { root, path(j) }. */
export function cellTree(key, base, params) {
  const n = height(params);
  if (banded(params)) { const t = buildBanded(key, base, n); return { root: t.spine[0], path: (j) => bandedPath(t, j) }; }
  const levels = buildTree(key, base, n);
  return { root: rootOf(levels), path: (j) => pathOf(levels, j) };
}

// canonical actions: everything the effect depends on is inside τ (binding completeness)
export function encodeKind(k) {
  if (k.type === 'transfer') return cat(u8(0), k.to, u64(k.lamports));
  if (k.type === 'invoke') return cat(u8(1), k.program, u16(k.metas.length),
    ...k.metas.map((m) => cat(m.pubkey, u8(m.isSigner ? 1 : 0), u8(m.isWritable ? 1 : 0))), u16(k.data.length), k.data);
  if (k.type === 'rotate') return cat(u8(2), k.mainRoot, k.recRoot);
  if (k.type === 'noop') return u8(3);
  if (k.type === 'batch') return cat(u8(4), u8(k.items.length), ...k.items.map(encodeKind));
  if (k.type === 'tip') return cat(u8(5), u64(k.lamports));
  if (k.type === 'session_grant') return cat(u8(6), k.key, u64(k.expiresSlot), u64(k.cap));
  if (k.type === 'session_revoke') return u8(7);
  if (k.type === 'veto') return u8(18);
  if (k.type === 'session_grant_falcon') return cat(u8(8), k.pkHash, u64(k.expiresSlot), u64(k.cap));
  if (k.type === 'solo') return cat(u8(9), encodeKind(k.inner));
  // the guard (docs/GUARD.md)
  if (k.type === 'bound') return cat(u8(10), u8(k.expect.length),
    ...k.expect.map((e) => cat(e.account, u8(e.what), i64(e.min), i64(e.max))), encodeKind(k.inner));
  if (k.type === 'set_policy') return cat(u8(11), u64(k.cap ?? 0), u64(k.window ?? 0), u64(k.hold ?? 0), u64(k.d0 ?? 0),
    u8((k.allow ?? []).length), ...(k.allow ?? []), u8(k.off ? 1 : 0));
  if (k.type === 'set_guardians') return cat(u8(12), k.tips[0], k.tips[1], u64(k.deposit));
  if (k.type === 'set_duress') return cat(u8(13), k.tip);
  if (k.type === 'set_heir') return cat(u8(14), k.to, k.tip, u64(k.wait));
  if (k.type === 'add_device') return cat(u8(15), u8(k.d), k.root);
  if (k.type === 'revoke_device') return cat(u8(16), u8(k.d));
  if (k.type === 'session_grant_wots') return cat(u8(17), k.root, u64(k.expiresSlot), u64(k.cap));
  throw new Error('kind');
}
export function encodeAction(a) {
  return cat(TAGS.action, a.cluster, a.program, a.label, u32(a.epoch), u8(a.track), u64(a.i), a.requestId, a.nextRoot, encodeKind(a.kind));
}
export const commitment = (c, actionBytes, s) => H(TAGS.commit, encodeCtx(c), u32(actionBytes.length), actionBytes, s);

// ---------------------------------------------------------------------------------------------------- program I/O
export const PROGRAM = address('678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe');
export const SYSTEM = address('11111111111111111111111111111111');
export const INSTRUCTIONS_SYSVAR = address('Sysvar1nstructions1111111111111111111111111');
const ae = getAddressEncoder();
export const addrBytes = (a) => Uint8Array.from(ae.encode(a));
const disc = (name) => sha256(te.encode('global:' + name)).subarray(0, 8);
const vec = (items) => cat(u32(items.length), ...items);

export async function vaultAddress(lbl) {
  const [pda] = await getProgramDerivedAddress({ programAddress: PROGRAM, seeds: [te.encode('frccr'), lbl] });
  return pda;
}

export const ixRegister = (vault, payer, lbl, p, mainRoot, recRoot) => ({
  programAddress: PROGRAM,
  accounts: [{ address: vault, role: AccountRole.WRITABLE }, { address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer }, { address: SYSTEM, role: AccountRole.READONLY }],
  data: cat(disc('register'), lbl, encodeParams(p), mainRoot, recRoot),
});
export const ixCommit = (vault, payer, track, i, j, digest) => ({
  programAddress: PROGRAM,
  accounts: [{ address: vault, role: AccountRole.WRITABLE }, { address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer }, { address: SYSTEM, role: AccountRole.READONLY }],
  data: cat(disc('commit'), u8(track), u64(i), u32(j), digest),
});
/** reveal: `votes` are vote-account addresses used as the finality witness (the program's finality guard). */
export const ixReveal = (vault, track, i, j, s, hd, path, actionBytes, remaining = [], votes = []) => ({
  programAddress: PROGRAM,
  accounts: [{ address: vault, role: AccountRole.WRITABLE }, ...votes.map((v) => ({ address: v, role: AccountRole.READONLY })), ...remaining],
  data: cat(disc('reveal'), u8(track), u64(i), u32(j), s, hd, vec(path), u32(actionBytes.length), actionBytes, u8(votes.length)),
});
/** Fast path: the session key pays `lamports` to `to` within its cap and expiry. */
export const ixSessionTransfer = (vault, session, to, lamports) => ({
  programAddress: PROGRAM,
  accounts: [{ address: vault, role: AccountRole.WRITABLE }, { address: session.address, role: AccountRole.READONLY_SIGNER, signer: session },
    { address: to, role: AccountRole.WRITABLE }],
  data: cat(disc('session_transfer'), u64(lamports)),
});
/** Fast path with a Falcon-512 session key: `sig` signs falcon_session_msg(program, label, epoch, seq, to, lamports),
 *  and `prepared` is the prepared key (falconPrepare) whose hash was granted. No signer besides the fee payer; any
 *  relayer may submit it. Needs a v1 transaction (about 2 KB). */
export const ixSessionTransferFalcon = (vault, to, lamports, seq, prepared, sig) => ({
  programAddress: PROGRAM,
  accounts: [{ address: vault, role: AccountRole.WRITABLE }, { address: to, role: AccountRole.WRITABLE }],
  data: cat(disc('session_transfer_falcon'), u64(lamports), u64(seq), u32(prepared.length), prepared, u32(sig.length), sig),
});
/** Grow a vault created before the session scheme and counter existed (permissionless; the payer funds the rent). */
export const ixMigrate = (vault, payer) => ({
  programAddress: PROGRAM,
  accounts: [{ address: vault, role: AccountRole.WRITABLE }, { address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer }, { address: SYSTEM, role: AccountRole.READONLY }],
  data: disc('migrate'),
});
export const ixPoke = (vault) => ({ programAddress: PROGRAM, accounts: [{ address: vault, role: AccountRole.WRITABLE }], data: disc('poke') });

// the guard (docs/GUARD.md)
const W = (vault) => ({ address: vault, role: AccountRole.WRITABLE });
const payerSys = (payer) => [{ address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer }, { address: SYSTEM, role: AccountRole.READONLY }];
/** Execute the held action after its hold (permissionless); `remaining` are the action's accounts, as for a reveal. */
export const ixExecuteHeld = (vault, actionBytes, remaining = []) => ({ programAddress: PROGRAM, accounts: [W(vault), ...remaining],
  data: cat(disc('execute_held'), u32(actionBytes.length), actionBytes) });
/** Veto with a key: the bare credential of the current attempt on `track` (main, recovery or a device). */
export const ixVeto = (vault, track, i, j, s, hd, path) => ({ programAddress: PROGRAM, accounts: [W(vault)],
  data: cat(disc('veto'), u8(track), u64(i), u32(j), s, hd, vec(path)) });
/** Start a recovery claim: the recovery key's current credential, revealed directly (programs/frccr `recovery_claim`). */
export const ixRecoveryClaim = (vault, i, j, s, hd, path) => ({ programAddress: PROGRAM, accounts: [W(vault)],
  data: cat(disc('recovery_claim'), u64(i), u32(j), s, hd, vec(path)) });
/** Finish a recovery claim once its wait is over (programs/frccr `recovery_finish`); anyone may send it. */
export const ixRecoveryFinish = (vault) => ({ programAddress: PROGRAM, accounts: [W(vault)], data: disc('recovery_finish') });
/** Veto with a hash chain: who 0 or 1 a guardian (the payer pays the veto deposit), 2 the duress code. */
export const ixVetoChain = (vault, payer, who, x) => ({ programAddress: PROGRAM, accounts: [W(vault), ...payerSys(payer)],
  data: cat(disc('veto_chain'), u8(who), x) });
export const ixHeirClaim = (vault, x) => ({ programAddress: PROGRAM, accounts: [W(vault)], data: cat(disc('heir_claim'), x) });
export const ixHeirFinish = (vault, heir) => ({ programAddress: PROGRAM, accounts: [W(vault), { address: heir, role: AccountRole.WRITABLE }],
  data: disc('heir_finish') });
/** Hash-only quick pay: a Winternitz signature by the session's leaf seq - base, and the leaf's path. Needs a v1 transaction. */
export const ixSessionTransferWots = (vault, to, lamports, seq, sig, path) => ({ programAddress: PROGRAM,
  accounts: [W(vault), { address: to, role: AccountRole.WRITABLE }],
  data: cat(disc('session_transfer_wots'), u64(lamports), u64(seq), u32(sig.length), sig, u32(path.length), path) });

export const GUARD = { LEN: 765, DEVICES: 4, TRACK_DEVICE0: 2, CHAIN_LEN: 1024, WOTS_HEIGHT: 10, MAX_SLOTS: 6_048_000 };
const chainTag = tag('frccr.v3.chain');
export const chainStep = (x) => H(chainTag, x);
/** The tip to store for a chain made from `seed` (48 bytes): H^1024(seed). */
export function chainTip(seed) { let x = seed; for (let k = 0; k < GUARD.CHAIN_LEN; k++) x = chainStep(x); return x; }
/** The value to reveal after `used` earlier reveals (the count is on chain): H^(1023 - used)(seed). */
export function chainCredential(seed, used) { let x = seed; for (let k = 0; k < GUARD.CHAIN_LEN - 1 - used; k++) x = chainStep(x); return x; }

// Winternitz one-time keys for hash-only quick pay (crates/frccr-core/src/guard.rs): base 16, 67 chains of 32 bytes
const k256 = (...parts) => keccak_256(cat(...parts));
const WT = { sk: tag('frccr.v3.wots-sk'), chain: tag('frccr.v3.wots-chain'), leaf: tag('frccr.v3.wots-leaf'),
  node: tag('frccr.v3.wots-node'), msg: tag('frccr.v3.wots-msg'), seed: tag('frccr.v3.wots-seed') };
export const wotsSeed = (key, lbl, epoch, track, cell) => k256(WT.seed, key, lbl, u32(epoch), u8(track), u64(cell));
export const wotsMsg = (program, lbl, epoch, seq, to, lam) => k256(WT.msg, program, lbl, u32(epoch), u64(seq), to, u64(lam));
function wotsDigits(m) {
  const d = new Uint8Array(67);
  for (let k = 0; k < 32; k++) { d[2 * k] = m[k] >> 4; d[2 * k + 1] = m[k] & 15; }
  let cs = 0; for (let k = 0; k < 64; k++) cs += 15 - d[k];
  d[64] = (cs >> 8) & 15; d[65] = (cs >> 4) & 15; d[66] = cs & 15;
  return d;
}
const wotsClimb = (lbl, epoch, leaf, chain, from, to, x) => { for (let s = from; s < to; s++) x = k256(WT.chain, lbl, u32(epoch), u32(leaf), Uint8Array.of(chain, s), x); return x; };
const wotsSk = (seed, leaf, chain) => k256(WT.sk, seed, u32(leaf), u8(chain));
export function wotsLeaf(seed, lbl, epoch, leaf) {
  const ends = []; for (let k = 0; k < 67; k++) ends.push(wotsClimb(lbl, epoch, leaf, k, 0, 15, wotsSk(seed, leaf, k)));
  return k256(WT.leaf, ...ends);
}
/** Every level of a session's tree, leaves first. About 690,000 Keccak calls: build it once per session and keep it. */
export function wotsTree(seed, lbl, epoch) {
  const levels = [Array.from({ length: 1 << GUARD.WOTS_HEIGHT }, (_, l) => wotsLeaf(seed, lbl, epoch, l))];
  while (levels[levels.length - 1].length > 1) {
    const p = levels[levels.length - 1]; const n = [];
    for (let k = 0; k < p.length; k += 2) n.push(k256(WT.node, p[k], p[k + 1]));
    levels.push(n);
  }
  return levels;
}
export const wotsRoot = (levels) => levels[levels.length - 1][0];
export function wotsPath(levels, leaf) { const out = []; let idx = leaf; for (let l = 0; l < levels.length - 1; l++) { out.push(levels[l][idx ^ 1]); idx >>= 1; } return cat(...out); }
export function wotsSign(seed, lbl, epoch, leaf, m) {
  const d = wotsDigits(m); const out = [];
  for (let k = 0; k < 67; k++) out.push(wotsClimb(lbl, epoch, leaf, k, 0, d[k], wotsSk(seed, leaf, k)));
  return cat(...out);
}

export const NONE = (1n << 64n) - 1n;
/** Bytes in a vault of the current layout (Vault::SPACE in programs/frccr, SPACE in programs/frccr-fast). A shorter
 * vault was made under an older layout and must be grown with `migrate` before the program will read it. */
export const VAULT_SPACE = 1200 + 765;
const GUARD_AT = 1200;
/** The guard region (docs/GUARD.md, offsets in crates/frccr-core/src/guard.rs); null for a vault not yet migrated. */
export function decodeGuard(b) {
  if (b.length < GUARD_AT + GUARD.LEN) return null;
  const g = b.subarray(GUARD_AT, GUARD_AT + GUARD.LEN);
  const dv = new DataView(g.buffer, g.byteOffset, g.byteLength);
  const r64 = (o) => dv.getBigUint64(o, true), r32 = (o) => dv.getUint32(o, true), bytes = (o, n) => g.slice(o, o + n);
  const zero = (x) => x.every((y) => y === 0);
  const chain = (o) => { const tip = bytes(o, 48); return zero(tip) ? null : { tip, uses: r32(o + 48) }; };
  const heldMature = r64(228);
  return {
    active: g[0] === 1, locked: g[1] === 1, openTrack: g[2],
    cap: r64(4), window: r64(12), hold: r64(20), winStart: r64(28), winSpent: r64(36), d0: r64(44),
    allow: Array.from({ length: 4 }, (_, k) => bytes(52 + 32 * k, 32)).filter((a) => !zero(a)),
    held: heldMature === 0n ? null : { digest: bytes(180, 48), mature: heldMature, epoch: r32(236) },
    guardians: [chain(240), chain(292)], guardDeposit: r64(344), duress: chain(352),
    heir: chain(436) && { to: bytes(404, 32), ...chain(436), wait: r64(488), claimAt: r64(496) },
    devices: Array.from({ length: 4 }, (_, k) => { const o = 504 + 61 * k; return { active: g[o] === 1, i: r64(o + 1), j: r32(o + 9), root: bytes(o + 13, 48) }; }),
    wotsBase: r64(748), wotsTrack: g[756], wotsCell: r64(757),
  };
}
export const heldDigest = (actionBytes) => H(tag('frccr.v3.held'), actionBytes);
/** A track's (i, j, root): main, recovery, or an active device branch (track 2 to 5); null if there is none. */
export function trackOf(v, t) {
  if (t === TRACK_MAIN) return v.main;
  if (t === TRACK_RECOVERY) return v.rec;
  const d = v.guard?.devices?.[t - GUARD.TRACK_DEVICE0];
  return d?.active ? d : null;
}
export function decodeVault(b) {
  const dv = new DataView(b.buffer, b.byteOffset, b.byteLength); let p = 8;
  const take = (n) => { const x = b.subarray(p, p + n); p += n; return x; };
  const r8 = () => b[p++], r32 = () => { const v = dv.getUint32(p, true); p += 4; return v; }, r64 = () => { const v = dv.getBigUint64(p, true); p += 8; return v; };
  const lbl = take(32), bump = r8();
  const params = { cluster: take(32), a_log2: r8(), m: r8(), dcom: r32(), drev: r32(), d0: r64(), g: r32(), cap: r8() };
  const epoch = r32(), mode = r8();
  const track = () => ({ i: r64(), j: r32(), root: take(48) });
  const main = track(), rec = track();
  const openAt = r64(), cLen = r8();
  const c = Array.from({ length: 8 }, () => take(48)).slice(0, cLen);
  const recent = Array.from({ length: 32 }, () => take(16));
  p += 1; // recent_pos
  const session = b.length >= p + 56 ? { key: take(32), expiresSlot: r64(), cap: r64(), spent: r64() } : null;
  if (session && b.length >= p + 9) { session.scheme = r8(); session.seq = r64(); }
  const claimAt = b.length >= p + 8 ? r64() : 0n;
  return { label: lbl, bump, params, epoch, mode, main, rec, openAt, c, recent, session, claimAt, guard: decodeGuard(b) };
}

/** Phase of the current attempt at slot `slot`, applying a due death the way the program does (clock projection).
 * `track` is the caller's track (default: the account's current one). `cur` is that track's state (null for a device
 * that is not active), `usable` says whether it may act in the account's mode, and `openTrack` is the track whose
 * attempt holds the open window (null when idle): a wallet on another track waits for it. */
export function project(v, slot, track) {
  const s = { ...v, main: { ...v.main }, rec: { ...v.rec }, c: [...v.c],
    guard: v.guard && { ...v.guard, devices: v.guard.devices.map((x) => ({ ...x })) } };
  const ot = s.mode === 1 ? TRACK_RECOVERY : (s.guard?.openTrack ?? TRACK_MAIN);
  const d = BigInt(s.params.dcom), r = BigInt(s.params.drev), S = BigInt(slot);
  let phase = 'idle';
  if (s.openAt !== NONE) phase = S <= s.openAt + d ? 'open' : S <= s.openAt + d + r ? 'reveal' : 'dead';
  if (phase === 'dead' && s.mode !== 2) {
    s.openAt = NONE; s.c = []; phase = 'idle';
    if (ot >= GUARD.TRACK_DEVICE0) {
      const dv = s.guard?.devices[ot - GUARD.TRACK_DEVICE0];
      if (dv?.active) { if (dv.j + 1 >= attempts(s.params)) dv.active = false; else dv.j += 1; }
    } else {
      const t = ot === TRACK_RECOVERY ? s.rec : s.main;
      t.j += 1;
      if (t.j >= attempts(s.params)) {
        // entering recovery mode skips the recovery attempt that was current (frccr_core::machine::enter_recovery)
        if (s.mode === 0) s.rec.j = enterRecovery(s.rec.j, s.params);
        s.mode = s.mode === 0 ? 1 : 2;
      }
    }
  }
  const tr = track ?? (s.mode === 1 ? TRACK_RECOVERY : TRACK_MAIN);
  const cur = trackOf(s, tr);
  const usable = s.mode !== 2 && cur !== null && (s.mode === 1 ? tr === TRACK_RECOVERY : tr !== TRACK_RECOVERY);
  return { ...s, phase, track: tr, cur, usable, openTrack: phase === 'idle' ? null : ot };
}
