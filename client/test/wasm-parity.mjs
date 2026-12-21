// The Rust/WebAssembly core and the JavaScript implementation must agree: labels, roots, and the bytes they decide.
import { randomBytes } from 'node:crypto';
import { sha256 } from '@noble/hashes/sha2';
import * as F from '../frccr.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
import { Wallet } from '../wallet.mjs';

const core = await loadCore();
let bad = 0;
const ok = (name, c) => { if (!c) bad++; console.log(c ? 'PASS' : 'FAIL', name); };
for (let t = 0; t < 5; t++) {
  const key = new Uint8Array(randomBytes(64));
  ok(`label ${t}`, F.eq(core.label(key), F.label(key)));
  for (const shape of [0, F.SHAPE_BANDED]) {
    const P = { cluster: sha256(new Uint8Array([t])), a_log2: shape | (1 + t), m: 2, dcom: 4, drev: 20, d0: 1000, g: 4, cap: 3 };
    const base = { key, params: P, rpc: 'http://127.0.0.1:1', payer: null };
    const js = new Wallet(base), rs = new WasmWallet(base);
    const name = `${shape ? 'banded' : 'flat'} A=2^${1 + t}`;
    for (const [e, i] of [[0, 0], [0, 7], [3, 2]]) ok(`root epoch ${e} cell ${i} (${name})`, F.eq(js.root(e, i), rs.root(e, i)));
  }
}
const key = new Uint8Array(randomBytes(64));
const P = { cluster: sha256(new Uint8Array([9])), a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
const w = new WasmWallet({ key, params: P, rpc: 'http://127.0.0.1:1', payer: null });
let t0 = performance.now(); w.root(0, 0); const ms = performance.now() - t0;
console.log(`timing: 2^16-attempt tree in WebAssembly (Node) ${ms.toFixed(0)} ms`);
const wb = new WasmWallet({ key, params: { ...P, a_log2: F.SHAPE_BANDED | 16 }, rpc: 'http://127.0.0.1:1', payer: null });
t0 = performance.now(); wb.root(0, 0);
console.log(`timing: 2^16-attempt banded tree in WebAssembly (Node) ${(performance.now() - t0).toFixed(0)} ms`);
console.log(bad ? `${bad} mismatches` : 'Rust/WebAssembly and JavaScript agree');
process.exit(bad ? 1 : 0);
