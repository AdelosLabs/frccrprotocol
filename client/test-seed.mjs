// Seed-derived keys: the JavaScript core matches the Rust vector in crates/frccr-core (seed_keys_vector).
import * as F from './frccr.mjs';
const [m, r] = F.seedKeys(new Uint8Array(32).fill(0x11));
const want = 'b4d54434fd1347b38ebb3dd69a97bd192313920213b17877892461db861675653edf374350c0f4d07e80a49b58f520228553fd991e57593ab35d53806204e10d';
if (F.hex(m) !== want || F.eq(m, r)) { console.error('seedKeys mismatch'); process.exit(1); }
console.log('seedKeys ok');
