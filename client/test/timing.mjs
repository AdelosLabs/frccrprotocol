import { randomBytes } from 'node:crypto';
import { sha256 } from '@noble/hashes/sha2';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
import { Wallet } from '../wallet.mjs';
await loadCore();
const P = { cluster: sha256(new Uint8Array([9])), a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
for (const [name, C] of [['WebAssembly', WasmWallet], ['JavaScript', Wallet]]) {
  const ts = [];
  for (let k = 0; k < 3; k++) { const w = new C({ key: new Uint8Array(randomBytes(64)), params: P, rpc: 'http://127.0.0.1:1', payer: null }); const t = performance.now(); w.root(0, 0); ts.push(performance.now() - t); }
  console.log(name, ts.map((x) => (x / 1000).toFixed(2) + ' s').join(', '));
}
