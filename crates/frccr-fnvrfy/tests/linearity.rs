//! The product s2 * h, as `verify` computes it (ntt, pointwise against a prepared key, intt_unscaled), equals
//! fn-dsa's product (signed_to_ext, int_to_NTT, mul_ntt with the key's ext_to_int, NTT_to_int) for EVERY input.
//!
//! Why a finite test covers every input: both computations are bilinear over Z_q in (s2, c), where c is the public
//! key's encoded values. fn-dsa's is (Montgomery arithmetic mod q is linear); ours is too, provided no step wraps or
//! overflows 64 bits, which the Kani harnesses in crates/frccr-kani (fnvrfy_*) prove for all inputs below q. Two
//! bilinear maps that agree on every pair of basis vectors (e_i, e_j) agree everywhere. So this test checks all
//! 512 x 512 pairs, and nothing is sampled.
//!
//! Heavy in a debug build: run with `cargo test --release -p frccr-fnvrfy --test linearity -- --ignored`.

use fn_dsa_comm::mq;
use frccr_fnvrfy as fv;

const LOGN: u32 = 9;
const Q: u32 = fv::Q;

/// An encoded public key whose j-th value is 1 and every other value 0 (header 0x09, 14 bits per value, LSB first).
fn basis_pk(j: usize) -> Vec<u8> {
    let mut pk = vec![0u8; fv::PK_LEN];
    pk[0] = 0x09;
    let bit = 14 * j;
    pk[1 + bit / 8] |= 1 << (bit % 8);
    pk
}

#[test]
#[ignore = "262,144 products: run in release"]
fn the_product_equals_fn_dsa_on_every_pair_of_basis_vectors() {
    let mut checked = 0u32;
    for j in 0..fv::N {
        let pk = basis_pk(j);
        let prepared = fv::prepare(&pk).expect("a basis key decodes");
        // fn-dsa's key: its decoded values, taken to its internal representation (already in NTT form)
        let mut h = [0u16; fv::N];
        h[j] = 1;
        mq::mqpoly_ext_to_int(LOGN, &mut h);
        for i in 0..fv::N {
            // ours
            let mut s2 = [0u32; fv::N];
            s2[i] = 1;
            fv::ntt(&mut s2);
            fv::pointwise(&mut s2, &prepared[..2 * fv::N]);
            fv::intt_unscaled(&mut s2);
            // fn-dsa's
            let mut e = [0i16; fv::N];
            e[i] = 1;
            let mut t = [0u16; fv::N];
            mq::mqpoly_signed_to_ext(LOGN, &e, &mut t);
            mq::mqpoly_ext_to_int(LOGN, &mut t);
            mq::mqpoly_int_to_NTT(LOGN, &mut t);
            mq::mqpoly_mul_ntt(LOGN, &mut t, &h);
            mq::mqpoly_NTT_to_int(LOGN, &mut t);
            mq::mqpoly_int_to_ext(LOGN, &mut t);
            for k in 0..fv::N {
                assert!(u64::from(s2[k]) < fv::INTT_BOUND, "bound at ({i}, {j}, {k})");
                assert_eq!(s2[k] % Q, u32::from(t[k]) % Q, "pair ({i}, {j}), coefficient {k}");
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 512 * 512);
}
