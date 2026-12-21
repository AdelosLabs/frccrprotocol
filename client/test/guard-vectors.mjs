// Shared vectors for the guard: hash chains (guardians, duress, heir), the held-action digest and hash-only quick pay
// (Winternitz seeds, leaves, messages, signatures). This independent JavaScript implementation writes
// vectors/guard-v1.json with WRITE=1 and otherwise checks itself against it; crates/frccr-core/tests/guard_vectors.rs
// must reproduce every value in it byte for byte.
import fs from 'node:fs';
import * as F from '../frccr.mjs';

const FILE = new URL('../../vectors/guard-v1.json', import.meta.url);
const hex = (b) => Buffer.from(b).toString('hex');
const fill = (n, v) => new Uint8Array(n).fill(v);

const seed = fill(48, 0x11);
const key = fill(64, 0x21), lbl = fill(32, 0x31), program = fill(32, 0x41), to = fill(32, 0x51);
const [epoch, track, cell, leaf, seq, lamports] = [3, 0, 9, 5, 77n, 123456n];
const ws = F.wotsSeed(key, lbl, epoch, track, cell);
const m = F.wotsMsg(program, lbl, epoch, seq, to, lamports);
const out = {
  chain: { seed: hex(seed), step: hex(F.chainStep(seed)), tip: hex(F.chainTip(seed)),
           credential_0: hex(F.chainCredential(seed, 0)), credential_5: hex(F.chainCredential(seed, 5)) },
  held: { action: hex(new TextEncoder().encode('a held action')), digest: hex(F.heldDigest(new TextEncoder().encode('a held action'))) },
  wots: { key: hex(key), label: hex(lbl), program: hex(program), to: hex(to), epoch, track, cell, leaf, seq: Number(seq), lamports: Number(lamports),
          seed: hex(ws), leaf_hash: hex(F.wotsLeaf(ws, lbl, epoch, leaf)), msg: hex(m), sig: hex(F.wotsSign(ws, lbl, epoch, leaf, m)) },
};

if (process.env.WRITE) {
  fs.writeFileSync(FILE, JSON.stringify(out, null, 1) + '\n');
  console.log('wrote vectors/guard-v1.json');
} else {
  const want = JSON.parse(fs.readFileSync(FILE, 'utf8'));
  const same = JSON.stringify(want) === JSON.stringify(out);
  console.log(same ? 'PASS guard vectors' : 'FAIL guard vectors differ from vectors/guard-v1.json');
  process.exit(same ? 0 : 1);
}
