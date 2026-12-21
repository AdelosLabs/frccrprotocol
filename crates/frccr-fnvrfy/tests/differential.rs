//! frccr-fnvrfy against fn-dsa 0.4.0, the library our signer uses: the same answer for valid signatures, for every
//! kind of corruption, and for encodings built at the edges of what fn-dsa accepts.

use fn_dsa::{sign_key_size, signature_size, vrfy_key_size, KeyPairGenerator, KeyPairGeneratorStandard, SigningKey,
             SigningKeyStandard, VerifyingKey, VerifyingKey512, DOMAIN_NONE, FN_DSA_LOGN_512, HASH_ID_RAW};
use frccr_fnvrfy as fv;

/// xorshift64: reproducible inputs, not secrets.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
}
impl fn_dsa_comm::RngCore for Rng {
    fn next_u32(&mut self) -> u32 { self.next() as u32 }
    fn next_u64(&mut self) -> u64 { self.next() }
    fn fill_bytes(&mut self, d: &mut [u8]) { for b in d { *b = self.next() as u8; } }
    fn try_fill_bytes(&mut self, d: &mut [u8]) -> Result<(), fn_dsa_comm::RngError> { self.fill_bytes(d); Ok(()) }
}
impl fn_dsa_comm::CryptoRng for Rng {}

fn reference(pk: &[u8], sig: &[u8], msg: &[u8]) -> bool {
    VerifyingKey512::decode(pk).is_some_and(|k| k.verify(sig, &DOMAIN_NONE, &HASH_ID_RAW, msg))
}

fn keypair(rng: &mut Rng) -> (SigningKeyStandard, Vec<u8>) {
    let mut sk = vec![0u8; sign_key_size(FN_DSA_LOGN_512)];
    let mut pk = vec![0u8; vrfy_key_size(FN_DSA_LOGN_512)];
    KeyPairGeneratorStandard::default().keygen(FN_DSA_LOGN_512, rng, &mut sk, &mut pk);
    (SigningKeyStandard::decode(&sk).unwrap(), pk)
}

fn sign(sk: &mut SigningKeyStandard, rng: &mut Rng, msg: &[u8]) -> Vec<u8> {
    let mut sig = vec![0u8; signature_size(FN_DSA_LOGN_512)];
    sk.sign(rng, &DOMAIN_NONE, &HASH_ID_RAW, msg, &mut sig);
    sig
}

fn agree(pk: &[u8], sig: &[u8], msg: &[u8], what: &str) -> bool {
    let want = reference(pk, sig, msg);
    assert_eq!(fv::verify_pk(pk, sig, msg), want, "{what}");
    want
}

#[test]
fn shake256_matches_fn_dsa_for_every_length_across_three_blocks() {
    let mut rng = Rng(7);
    for len in 0..=3 * fv::RATE_BYTES + 9 {
        let data: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        let mut ours = fv::Shake256::new();
        // split the input at a random point, to cover absorbing in pieces at any alignment
        let cut = if len == 0 { 0 } else { rng.below(len + 1) };
        ours.absorb(&data[..cut]);
        ours.absorb(&data[cut..]);
        let mut out = ours.finish();
        let mut theirs = fn_dsa_comm::shake::SHAKE256::new();
        theirs.inject(&data);
        theirs.flip();
        let mut want = [0u8; 300];
        theirs.extract(&mut want);
        let got: Vec<u8> = (0..38).flat_map(|_| out.lane().to_le_bytes()).take(300).collect();
        assert_eq!(got, want.to_vec(), "length {len}, cut {cut}");
    }
}

#[test]
fn the_ntt_round_trips_and_multiplies_like_schoolbook() {
    let mut rng = Rng(11);
    let q = fv::Q as u64;
    for _ in 0..20 {
        let a: [u32; fv::N] = core::array::from_fn(|_| rng.below(fv::Q as usize) as u32);
        let b: [u32; fv::N] = core::array::from_fn(|_| rng.below(fv::Q as usize) as u32);
        // schoolbook product in Z_q[X]/(X^512 + 1)
        let mut want = [0u64; fv::N];
        for (i, &ai) in a.iter().enumerate() {
            for (j, &bj) in b.iter().enumerate() {
                let p = u64::from(ai) * u64::from(bj) % q;
                let k = (i + j) % fv::N;
                want[k] = if i + j < fv::N { (want[k] + p) % q } else { (want[k] + q - p) % q };
            }
        }
        let (mut x, mut y) = (a, b);
        fv::ntt(&mut x);
        fv::ntt(&mut y);
        let n_inv = (1..q).find(|v| v * fv::N as u64 % q == 1).unwrap();
        for i in 0..fv::N { x[i] = (u64::from(x[i]) * u64::from(y[i]) % q * n_inv % q) as u32; }
        fv::intt_unscaled(&mut x);
        assert!(x.iter().all(|&v| u64::from(v) < fv::INTT_BOUND), "intt output bound");
        assert_eq!(x.map(|v| u64::from(v) % q), want);
    }
}

#[test]
fn valid_signatures_verify_and_every_corruption_is_judged_as_fn_dsa_judges_it() {
    let mut rng = Rng(0x5eed_f00d_1234_5678);
    let mut accepted = 0;
    for key in 0..12 {
        let (mut sk, pk) = keypair(&mut rng);
        for n in 0..40 {
            let msg: Vec<u8> = (0..rng.below(300)).map(|_| rng.next() as u8).collect();
            let sig = sign(&mut sk, &mut rng, &msg);
            assert!(agree(&pk, &sig, &msg, "valid"), "a valid signature must verify (key {key}, message {n})");
            accepted += 1;

            // one bit flipped anywhere in the signature, the key or the message
            let mut s = sig.clone();
            let at = rng.below(s.len());
            s[at] ^= 1 << rng.below(8);
            agree(&pk, &s, &msg, "signature bit flip");
            let mut p = pk.clone();
            let at = rng.below(p.len());
            p[at] ^= 1 << rng.below(8);
            agree(&p, &sig, &msg, "key bit flip");
            let mut m = msg.clone();
            if m.is_empty() { m.push(0) } else { let at = rng.below(m.len()); m[at] ^= 1 << rng.below(8); }
            agree(&pk, &sig, &m, "message bit flip");

            // a random byte anywhere in the compressed s2, and noise in the zero padding
            let mut s = sig.clone();
            let at = 41 + rng.below(s.len() - 41);
            s[at] = rng.next() as u8;
            agree(&pk, &s, &msg, "s2 byte replaced");
            let mut s = sig.clone();
            let last = s.len() - 1;
            s[last] |= 1;
            agree(&pk, &s, &msg, "padding not zero");

            // wrong lengths and headers
            agree(&pk, &sig[..sig.len() - 1], &msg, "short signature");
            let mut s = sig.clone();
            s.push(0);
            agree(&pk, &s, &msg, "long signature");
            let mut s = sig.clone();
            s[0] = 0x3a;
            agree(&pk, &s, &msg, "header for degree 1024");
            agree(&pk[..pk.len() - 1], &sig, &msg, "short key");
        }
    }
    assert_eq!(accepted, 12 * 40);
}

#[test]
fn edge_encodings_are_judged_as_fn_dsa_judges_them() {
    let mut rng = Rng(99);
    let (mut sk, pk) = keypair(&mut rng);
    let msg = b"edges";
    let sig = sign(&mut sk, &mut rng, msg);

    // a key value of exactly q, then q - 1, in the first and the last group of four
    for (group, slot) in [(0, 0), (0, 3), (127, 0), (127, 3)] {
        for v in [fv::Q as u64, fv::Q as u64 - 1, 0x3FFF] {
            let mut p = pk.clone();
            let base = 1 + 7 * group;
            let mut w = [0u8; 8];
            w[..7].copy_from_slice(&p[base..base + 7]);
            let mut x = u64::from_le_bytes(w);
            x = (x & !(0x3FFF << (14 * slot))) | (v << (14 * slot));
            p[base..base + 7].copy_from_slice(&x.to_le_bytes()[..7]);
            agree(&p, &sig, msg, "key value at the bound");
        }
    }
    // headers of the key
    for h in [0x00u8, 0x08, 0x0a, 0x19, 0x89] {
        let mut p = pk.clone();
        p[0] = h;
        agree(&p, &sig, msg, "key header");
    }
    // s2 all zero: the nonce and header kept, every value +0 (sign 0, low bits 0, stop bit at once)
    let mut s = sig.clone();
    for b in s[41..].iter_mut() { *b = 0; }
    // each value is nine bits: eight zero bits, then the stop bit
    for k in 0..fv::N { let bit = k * 9 + 8; s[41 + bit / 8] |= 1 << (bit % 8); }
    assert!(!agree(&pk, &s, msg, "s2 all zero"), "fn-dsa refuses s2 = 0");
    // "-0" as the first value: sign bit set, magnitude 0
    let mut s = s.clone();
    s[41] |= 1;
    agree(&pk, &s, msg, "minus zero");
    // random signatures with a valid header: almost all refused, the same way
    for _ in 0..2000 {
        let mut s: Vec<u8> = (0..fv::SIG_LEN).map(|_| rng.next() as u8).collect();
        s[0] = 0x39;
        agree(&pk, &s, msg, "random");
    }
}
