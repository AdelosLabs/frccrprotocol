//! Falcon-512 (FN-DSA) session keys for FR-CCR.
//!
//! A session key is derived from the owner's hash-only key, the account label, the epoch and a session number, so
//! every device holding the key rebuilds the same session key with no stored state, as Rule D needs. The vault stores
//! only `falcon_key_hash` of the prepared key (`prepare`, granted by a hash-only action), and the program checks one
//! signature over `falcon_session_msg` per transfer, against the prepared key the payment carries. The root, rotation and revocation never depend on Falcon.

use fn_dsa::{
    signature_size, sign_key_size, vrfy_key_size, CryptoRng, KeyPairGenerator, KeyPairGenerator512, RngCore,
    RngError, SigningKey, SigningKey512, VerifyingKey, VerifyingKey512, DOMAIN_NONE, FN_DSA_LOGN_512, HASH_ID_RAW,
    SHAKE256,
};
use frccr_core as fr;

pub const SK_LEN: usize = sign_key_size(FN_DSA_LOGN_512);
pub const PK_LEN: usize = vrfy_key_size(FN_DSA_LOGN_512);
pub const SIG_LEN: usize = signature_size(FN_DSA_LOGN_512);

/// SHAKE256 as a deterministic byte stream, for key generation from a seed.
struct Xof(SHAKE256);
impl Xof {
    fn new(seed: &[u8]) -> Self { let mut x = SHAKE256::new(); x.inject(seed); x.flip(); Xof(x) }
}
impl CryptoRng for Xof {}
impl RngCore for Xof {
    fn next_u32(&mut self) -> u32 { let mut b = [0u8; 4]; self.0.extract(&mut b); u32::from_le_bytes(b) }
    fn next_u64(&mut self) -> u64 { let mut b = [0u8; 8]; self.0.extract(&mut b); u64::from_le_bytes(b) }
    fn fill_bytes(&mut self, dest: &mut [u8]) { self.0.extract(dest) }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), RngError> { self.0.extract(dest); Ok(()) }
}

/// Seed of session key number `n` for this account and epoch. It depends on the owner's secret key, so only the owner
/// can derive it, and on the epoch, so a rotation retires every session key derived before it.
pub fn seed(key: &fr::Key, label: &[u8; 32], epoch: u32, n: u32) -> fr::Digest {
    fr::h(b"frccr.v2.falcon-seed\0", &[key, label, &epoch.to_le_bytes(), &n.to_le_bytes()])
}

/// A Falcon-512 key pair from a seed: (signing key, verifying key).
pub fn keypair(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let mut sk = vec![0u8; SK_LEN];
    let mut pk = vec![0u8; PK_LEN];
    let mut g = Box::new(KeyPairGenerator512::default());
    g.keygen(FN_DSA_LOGN_512, &mut Xof::new(seed), &mut sk, &mut pk);
    (sk, pk)
}

/// Sign `msg`. `rnd` seeds the signer's randomness; it must be fresh for each signature (the host passes 32 random
/// bytes). Returns None if the signing key does not decode.
pub fn sign(sk: &[u8], msg: &[u8], rnd: &[u8]) -> Option<Vec<u8>> {
    let mut k = Box::new(SigningKey512::decode(sk)?);
    let mut sig = vec![0u8; SIG_LEN];
    let mut r = Xof::new(&[b"frccr.v2.falcon-rnd\0".as_slice(), rnd, msg].concat());
    k.sign(&mut r, &DOMAIN_NONE, &HASH_ID_RAW, msg, &mut sig)?;
    Some(sig)
}

/// The prepared form of `pk` that payments carry (crates/frccr-fnvrfy `prepare`), or None for a key that does not
/// decode.
pub fn prepare(pk: &[u8]) -> Option<Vec<u8>> { frccr_fnvrfy::prepare(pk).map(|p| p.to_vec()) }

/// The name a vault stores for `pk`: `falcon_key_hash` of its prepared form.
pub fn key_hash(pk: &[u8]) -> Option<[u8; 32]> { frccr_fnvrfy::prepare(pk).map(|p| fr::falcon_key_hash(&p)) }

pub fn verify(pk: &[u8], sig: &[u8], msg: &[u8]) -> bool {
    VerifyingKey512::decode(pk).map(|v| v.verify(sig, &DOMAIN_NONE, &HASH_ID_RAW, msg)).unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn msg(seq: u64, lamports: u64) -> fr::Digest { fr::falcon_session_msg(&[1; 32], &[2; 32], 0, seq, &[3; 32], lamports) }

    #[test]
    fn derive_sign_verify() {
        let key = [7u8; fr::KEY_LEN];
        let (sk, pk) = keypair(&seed(&key, &[2; 32], 0, 0));
        assert_eq!(pk.len(), fr::FALCON512_PK_LEN);
        // stateless: a second device derives the same key pair
        assert_eq!(keypair(&seed(&key, &[2; 32], 0, 0)), (sk.clone(), pk.clone()));
        let m = msg(0, 1000);
        let s = sign(&sk, &m, &[9; 32]).unwrap();
        assert!(verify(&pk, &s, &m));
        // the program's check, against the prepared key a payment carries, agrees
        let p = prepare(&pk).unwrap();
        assert_eq!(p.len(), fr::FALCON512_PREPARED_LEN);
        assert!(frccr_fnvrfy::verify(&frccr_fnvrfy::Prepared::from_bytes(&p).unwrap(), &s, &m));
        assert!(!frccr_fnvrfy::verify(&frccr_fnvrfy::Prepared::from_bytes(&p).unwrap(), &s, &msg(1, 1000)));
        // the signature binds the counter, the amount, and the key
        assert!(!verify(&pk, &s, &msg(1, 1000)));
        assert!(!verify(&pk, &s, &msg(0, 1001)));
        let (_, pk2) = keypair(&seed(&key, &[2; 32], 0, 1));
        assert!(!verify(&pk2, &s, &m));
        // another epoch or another owner gives another key
        assert_ne!(keypair(&seed(&key, &[2; 32], 1, 0)).1, pk);
        assert_ne!(keypair(&seed(&[8u8; fr::KEY_LEN], &[2; 32], 0, 0)).1, pk);
    }

    #[test]
    fn vectors() {
        let key = [7u8; fr::KEY_LEN];
        let (sk, pk) = keypair(&seed(&key, &[2; 32], 0, 0));
        let s = sign(&sk, &msg(0, 1000), &[9; 32]).unwrap();
        let hex = |b: &[u8]| b.iter().map(|x| format!("{:02x}", x)).collect::<String>();
        println!("falcon key_hash {}", hex(&key_hash(&pk).unwrap()));
        println!("falcon sig_len {} first16 {}", s.len(), hex(&s[..16]));
    }
}
