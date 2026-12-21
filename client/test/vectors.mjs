// Shared vectors: the JavaScript wallet against vectors/frccr-v2.json, which frccr-core generates and checks too.
// A mismatch in "intermediate" names the first step that differs; "accumulated_256" covers 256 varied cases in one
// digest; "trap" is a path with one bit flipped at the very end, which a compare that stops early would accept.
import fs from 'node:fs';
import * as F from '../frccr.mjs';

const V = JSON.parse(fs.readFileSync(new URL('../../vectors/frccr-v2.json', import.meta.url), 'utf8'));
const te = (s) => new TextEncoder().encode(s);
const u32 = (v) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, v, true); return b; };
const u64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b; };
const fill = (n, v) => new Uint8Array(n).fill(v);
const unhex = (s) => Uint8Array.from(s.match(/../g).map((x) => parseInt(x, 16)));

let bad = 0;
const check = (name, ok) => { if (!ok) bad++; console.log(ok ? 'PASS' : 'FAIL', name); };

const params = (o = {}) => ({ cluster: fill(32, 0x22), a_log2: 2, m: 2, dcom: 3, drev: 6, d0: 5000, g: 2, cap: 3, ...o });
const ctx = (p, key, j) => ({ paramsHash: F.paramsHash(p), cluster: p.cluster, program: fill(32, 0x33), label: F.label(key), epoch: 0, track: F.TRACK_MAIN, i: 0, j });
const action = (p, key, kind, o = {}) => F.encodeAction({ cluster: p.cluster, program: fill(32, 0x33), label: F.label(key), epoch: 0, track: 0, i: 0,
  requestId: fill(16, 0x44), nextRoot: fill(F.N, 0x55), kind, ...o });
// the program's check, written out here because the wallet never needs it
const rootFromPath = (c, hd, path) => {
  const cell = F.cat(c.label, u32(c.epoch), Uint8Array.of(c.track), u64(c.i));
  let acc = F.leaf(c, hd), idx = c.j;
  path.forEach((sib, lvl) => { const parent = idx >> 1; acc = idx & 1 ? F.node(cell, lvl, parent, sib, acc) : F.node(cell, lvl, parent, acc, sib); idx = parent; });
  return acc;
};

// intermediate
{
  const key = fill(64, 0x11), p = params(), c = ctx(p, key, 1);
  const s = F.secret(key, c), hd = F.head(c, s), lv = F.buildTree(key, { ...c, j: 0 }, p.a_log2), path = F.pathOf(lv, 1);
  const act = action(p, key, { type: 'transfer', to: fill(32, 0x66), lamports: 123456789 });
  const [sm, sr] = F.seedKeys(fill(32, 0x77));
  const got = {
    key, h_empty: F.H(te('t\0')), params_hash: F.paramsHash(p), label: F.label(key), ctx_j1: F.encodeCtx(c),
    secret_j1: s, head_j1: hd, leaf_j1: F.leaf(c, hd), path_j1_0: path[0], path_j1_1: path[1], root: F.rootOf(lv),
    action: act, commit_j1: F.commitment(c, act, s), seed: fill(32, 0x77), seed_key_main: sm, seed_key_recovery: sr,
  };
  for (const k of Object.keys(V.intermediate)) check(`intermediate ${k}`, got[k] !== undefined && F.hex(got[k]) === V.intermediate[k]);
}

// accumulated: the same 256 cases as frccr-core/tests/vectors.rs
{
  let acc = new Uint8Array(F.N);
  for (let n = 0; n < 256; n++) {
    const key = F.cat(F.H(te('frccr.vectors.key\0'), u32(n), Uint8Array.of(0)), F.H(te('frccr.vectors.key\0'), u32(n), Uint8Array.of(1)).subarray(0, 64 - F.N));
    const p = params({ cluster: fill(32, n & 0xff), a_log2: 1 + (n % 4) });
    const j = n % (1 << p.a_log2);
    const c = { ...ctx(p, key, j), epoch: Math.floor(n / 7), track: n % 2, i: n * 3 };
    const s = F.secret(key, c), lv = F.buildTree(key, { ...c, j: 0 }, p.a_log2), hd = F.head(c, s);
    const kind = n % 3 === 0 ? { type: 'transfer', to: fill(32, (n & 0xff) ^ 0x5a), lamports: n * 1000003 }
      : n % 3 === 1 ? { type: 'noop' }
      : { type: 'batch', items: [{ type: 'transfer', to: fill(32, 0x66), lamports: n }, { type: 'tip', lamports: 5000 }] };
    const act = action(p, key, kind, { epoch: c.epoch, track: c.track, i: c.i });
    if (!F.eq(rootFromPath(c, hd, F.pathOf(lv, j)), F.rootOf(lv))) { check(`accumulated case ${n} path`, false); break; }
    acc = F.H(te('frccr.vectors.acc\0'), acc, F.label(key), s, hd, F.rootOf(lv), act, F.commitment(c, act, s));
  }
  check('accumulated_256', F.hex(acc) === V.accumulated_256);
}

// trap: the flipped path proves a different root, and a full-length compare must see it
{
  const key = fill(64, 0x11), p = params(), c = ctx(p, key, 1);
  const lv = F.buildTree(key, { ...c, j: 0 }, p.a_log2), hd = F.head(c, F.secret(key, c));
  const got = rootFromPath(c, hd, [unhex(V.trap.path_0), unhex(V.trap.path_1_flipped)]);
  check('trap proves the recorded root', F.hex(got) === V.trap.proves);
  check('trap is refused by F.eq', !F.eq(got, F.rootOf(lv)));
}

console.log(bad ? `${bad} FAILED` : `all shared vectors match (${Object.keys(V.intermediate).length} intermediate, 256 accumulated, trap)`);
process.exit(bad ? 1 : 0);
