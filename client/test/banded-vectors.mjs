// Vectors for the banded attempt tree (docs/SKEWED-TREE.md), written by this independent JavaScript implementation
// and checked by crates/frccr-core (banded_vectors_match_the_independent_js). Deterministic.
//   node test/banded-vectors.mjs > ../vectors/banded-v1.json      (or --check to compare with the file)
import fs from 'node:fs';
import * as F from '../frccr.mjs';

const hex = (b) => Buffer.from(b).toString('hex');
const te = (s) => new TextEncoder().encode(s);
const key = F.H(te('frccr.vectors.banded.key\0')).slice(0, 48);
const key64 = F.cat(key, key.slice(0, 16));
const cases = [];
for (const n of [1, 2, 5, 8]) {
  const params = { cluster: F.H(te('solana-vectors\0')).slice(0, 32), a_log2: F.SHAPE_BANDED | n, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 };
  const base = { paramsHash: F.paramsHash(params), cluster: params.cluster, program: new Uint8Array(32).fill(9), label: F.label(key64),
                 epoch: 3, track: F.TRACK_MAIN, i: 7, j: 0 };
  const t = F.buildBanded(key64, base, n);
  const js = [...new Set([0, 1, 2, 2 ** (n - 1) - 1, 2 ** n - 2, 2 ** n - 1].filter((j) => j >= 0 && j < 2 ** n))];
  const attempts = js.map((j) => {
    const c = { ...base, j }, hd = F.head(c, F.secret(key64, c)), path = F.bandedPath(t, j);
    if (!F.eq(F.bandedRootFromPath(c, hd, path, n), t.spine[0])) throw new Error(`self-check n ${n} j ${j}`);
    if (F.bandedRootFromPath(c, hd, path.slice(0, -1), n) !== null) throw new Error('a short path was accepted');
    return { j, head: hex(hd), path: path.map(hex) };
  });
  cases.push({ a_log2: params.a_log2, params_hash: hex(base.paramsHash), root: hex(t.spine[0]), attempts });
}
const out = JSON.stringify({ suite: 'frccr.v2 banded', key: hex(key64), epoch: 3, track: 0, cell: 7, program: hex(new Uint8Array(32).fill(9)), cases }, null, 1) + '\n';
if (process.argv.includes('--check')) {
  const want = fs.readFileSync(new URL('../../vectors/banded-v1.json', import.meta.url), 'utf8');
  if (want !== out) { console.error('banded vectors differ from vectors/banded-v1.json'); process.exit(1); }
  console.log(`banded vectors match (${cases.length} heights, ${cases.reduce((a, c) => a + c.attempts.length, 0)} attempts)`);
} else process.stdout.write(out);
