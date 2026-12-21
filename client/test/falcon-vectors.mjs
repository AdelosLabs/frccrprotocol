// Shared Falcon session vectors: the WebAssembly wallet against vectors/falcon-v3.json, which crates/frccr-falcon
// generates and checks (with the program's verifier). Key derivation, prepared key, granted hash, signed message and
// signature must match byte for byte.
import fs from 'node:fs';
import { loadCore } from '../wasm-wallet.mjs';

const V = JSON.parse(fs.readFileSync(new URL('../../vectors/falcon-v3.json', import.meta.url), 'utf8'));
const hex = (b) => Buffer.from(b).toString('hex');
const fill = (n, v) => new Uint8Array(n).fill(v);
let bad = 0;
const check = (name, ok) => { if (!ok) bad++; console.log(ok ? 'PASS' : 'FAIL', name); };

const core = await loadCore();
const key = fill(64, 0x11), lbl = fill(32, 0x22);
const { sk, pk } = core.falconKey(key, lbl, 3, 5);
check('the session key derived from the owner key', hex(pk) === V.pk);
const prepared = core.falconPrepare(pk);
check('the prepared key', hex(prepared) === V.prepared);
check('the granted hash', hex(core.falconKeyHash(pk)) === V.key_hash);
const msg = core.falconMsg(fill(32, 0x33), lbl, 3, 7n, fill(32, 0x66), 123456789n);
check('the signed message (48 bytes)', msg.length === 48 && hex(msg) === V.msg);
check('the signature for a fixed rnd', hex(core.falconSign(sk, fill(32, 0x77), msg)) === V.sig);
console.log(`${5 - bad} passed, ${bad} failed`);
process.exit(bad ? 1 : 0);
