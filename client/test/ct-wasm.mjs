// Timing test for the WebAssembly path, the twin of crates/frccr-core/tests/ct_dudect.rs: the functions
// the browser and phone wallets run on the owner key and session secrets, timed on a fixed input against random ones
// in random order (dudect: Reparaz, Balasch and Verbauwhede, 2017). Welch's t on the cropped samples should stay below
// 4.5 when timing does not depend on the secret. Evidence for this engine on this machine, not a proof.
//   node test/ct-wasm.mjs [samples]
import { randomBytes } from 'node:crypto';
import { loadCore } from '../wasm-wallet.mjs';

const core = await loadCore();
const N = Number(process.argv[2] || 20000);

function welch(a, b) {
  const crop = (v) => { v.sort((x, y) => x - y); v.length = Math.floor(v.length * 0.9); };
  crop(a); crop(b);
  const st = (v) => { const n = v.length, m = v.reduce((s, x) => s + x, 0) / n; return [m, v.reduce((s, x) => s + (x - m) ** 2, 0) / (n - 1), n]; };
  const [ma, va, na] = st(a), [mb, vb, nb] = st(b);
  return (ma - mb) / Math.sqrt(va / na + vb / nb);
}

function measure(name, len, samples, reps, f) {
  const fixed = new Uint8Array(len);
  const a = [], b = [];
  for (let i = 0; i < 2000; i++) f(randomBytes(len));            // warm up the JIT and the module
  for (let i = 0; i < samples; i++) {
    const cls = randomBytes(1)[0] & 1;
    const input = cls === 0 ? fixed : new Uint8Array(randomBytes(len));
    const t = process.hrtime.bigint();
    for (let r = 0; r < reps; r++) f(input);
    const d = Number(process.hrtime.bigint() - t);
    (cls === 0 ? a : b).push(d);
  }
  const t = welch(a, b);
  console.log(`${Math.abs(t) < 4.5 ? 'PASS' : 'LEAK?'} ${name}: |t| = ${Math.abs(t).toFixed(2)} over ${a.length}+${b.length} samples`);
  return Math.abs(t);
}

const lbl = new Uint8Array(32).fill(7);
const msg = new Uint8Array(48).fill(9);
const { sk } = core.falconKey(new Uint8Array(64).fill(1), lbl, 0, 0);
const worst = Math.max(
  measure('label (owner key)', 64, N, 8, (k) => core.label(k)),
  signing(Math.max(400, N / 25)),
);

// Signing: the secret is the session key, so the classes are one fixed key against fresh keys (made outside the
// timed region), with the same randomness for both.
function signing(samples) {
  const rnd = new Uint8Array(32).fill(3);
  const pool = Array.from({ length: 64 }, () => core.falconKey(new Uint8Array(randomBytes(64)), lbl, 0, 0).sk);
  for (let i = 0; i < 200; i++) core.falconSign(sk, rnd, msg);
  const a = [], b = [];
  for (let i = 0; i < samples; i++) {
    const cls = randomBytes(1)[0] & 1;
    const key = cls === 0 ? sk : pool[i % pool.length];
    const t = process.hrtime.bigint();
    core.falconSign(key, rnd, msg);
    (cls === 0 ? a : b).push(Number(process.hrtime.bigint() - t));
  }
  const t = Math.abs(welch(a, b));
  console.log(`${t < 4.5 ? 'PASS' : 'LEAK?'} Falcon signing (session key): |t| = ${t.toFixed(2)} over ${a.length}+${b.length} samples`);
  return t;
}
console.log(`largest |t| ${worst.toFixed(2)} (threshold 4.5)`);

// Falcon key generation is left out of the fixed-against-random test on purpose: it is a rejection loop (fn-dsa-kgen
// draws (f, g) from a SHAKE stream seeded from the owner key and draws again when a candidate fails invertibility, the
// norm bounds or the NTRU solve), so its time counts the rejected candidates. A fixed seed always takes the same number
// of tries and random seeds do not, so the t test would flag it every time (|t| 3 to 10 seen) for a reason that is not a
// leak: the rejected candidates are independent of the kept one, and the seed is a hash of the owner key. What is shown
// instead is the spread, in multiples of the fastest run.
const ts = [];
for (let i = 0; i < 200; i++) { const k = new Uint8Array(randomBytes(64)); const t = process.hrtime.bigint(); core.falconKey(k, lbl, 0, 0); ts.push(Number(process.hrtime.bigint() - t) / 1e6); }
ts.sort((x, y) => x - y);
const bins = {}; for (const t of ts) { const r = (Math.round((t / ts[0]) * 2) / 2).toFixed(1); bins[r] = (bins[r] || 0) + 1; }
console.log(`Falcon key generation (rejection loop, not judged by t): fastest ${ts[0].toFixed(1)} ms, median ${ts[100].toFixed(1)} ms; runs by multiple of the fastest: ${Object.entries(bins).sort((x, y) => x[0] - y[0]).map(([k, v]) => `${k}x ${v}`).join(', ')}`);
process.exit(0);
