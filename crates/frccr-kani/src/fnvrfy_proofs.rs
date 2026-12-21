//! Harnesses for crates/frccr-fnvrfy, the Falcon-512 verifier the programs run. Every input is symbolic, so each
//! harness is a proof over all inputs in its range, not a sample.
//!
//! - `fnvrfy_fwd2`, `fnvrfy_fwd4`, `fnvrfy_inv4`, `fnvrfy_inv2`: the NTT butterflies, exactly as the transforms call
//!   them. For twiddles below q and inputs below each pass's bound: no step wraps (each output equals the same
//!   expression in checked arithmetic, which Kani checks for overflow), and outputs stay below the next pass's bound.
//!   That each of these exact integer expressions is the butterfly mod q is algebra, proved in Isabelle:
//!   proofs/isabelle/fnvrfy/Butterflies.thy. (Asking the SAT solver for the congruences too ran for hours: products
//!   and remainders are nonlinear.) The passes chain the bounds:
//!   forward q, 2q, 4q, 6q, 8q, 10q; inverse q, 4q, 16q, 64q, 256q, then 512q = INTT_BOUND. With this, the transforms
//!   compute a bilinear map over Z_q, and tests/linearity.rs (every basis pair against fn-dsa) covers every input.
//! - `fnvrfy_keccak_round`: one lane-complemented round equals the FIPS 202 round for every state and every round
//!   constant, so `permute` (MASK, 24 rounds, MASK) equals the loop form.
//! - `fnvrfy_decode_never_panics`: the signature decoder on any bytes of any length up to 8, for 3 values (the loop
//!   body is the one that runs 512 times): it returns or refuses, never panics, and accepted values are residues
//!   below q, which is the forward NTT's input bound.

use frccr_fnvrfy as fv;

const Q: u64 = 12289;

fn below(b: u64) -> u64 { let v: u64 = kani::any(); kani::assume(v < b); v }

#[kani::proof]
fn fnvrfy_fwd2() {
    let (x, y, s) = (below(Q), below(Q), below(Q));
    let (u, v) = fv::fwd2(x, y, s);
    let t = y * s % Q;
    assert_eq!((u, v), (x + t, x + Q - t));
    assert!(u < 2 * Q && v < 2 * Q);
}

#[kani::proof]
fn fnvrfy_fwd4() {
    let b = below(8 * Q + 1);
    let a = [below(b), below(b), below(b), below(b)];
    let (s1, s2a, s2b) = (below(Q), below(Q), below(Q));
    let o = fv::fwd4(a, s1, s2a, s2b);
    // exact, in checked arithmetic
    let (x2, x3) = (a[2] * s1 % Q, a[3] * s1 % Q);
    let (y0, y2, y1, y3) = (a[0] + x2, a[0] + Q - x2, a[1] + x3, a[1] + Q - x3);
    let (z1, z3) = (y1 * s2a % Q, y3 * s2b % Q);
    assert_eq!(o, [y0 + z1, y0 + Q - z1, y2 + z3, y2 + Q - z3]);
    for v in o { assert!(v < b + 2 * Q); }
}

#[kani::proof]
fn fnvrfy_inv4() {
    let b = below(64 * Q + 1);
    let a = [below(b), below(b), below(b), below(b)];
    let (s1a, s1b, s2) = (below(Q), below(Q), below(Q));
    let o = fv::inv4(a, s1a, s1b, s2);
    let ib = fv::INTT_BOUND;
    let (y0, y1) = (a[0] + a[1], (a[0] + ib - a[1]) * s1a % Q);
    let (y2, y3) = (a[2] + a[3], (a[2] + ib - a[3]) * s1b % Q);
    assert_eq!(o, [y0 + y2, y1 + y3, (y0 + ib - y2) * s2 % Q, (y1 + ib - y3) * s2 % Q]);
    assert!(o[0] < 4 * b.max(1) && o[1] < 2 * Q && o[2] < Q && o[3] < Q);
}

#[kani::proof]
fn fnvrfy_inv2() {
    let b = below(256 * Q + 1);
    let (x, y, s) = (below(b), below(b), below(Q));
    let (u, v) = fv::inv2(x, y, s);
    let ib = fv::INTT_BOUND;
    assert_eq!((u, v), (x + y, (x + ib - y) * s % Q));
    assert!(u < ib && v < Q);
}

#[kani::proof]
#[kani::unwind(27)]
fn fnvrfy_keccak_round() {
    let a: [u64; 25] = kani::any();
    let rc: u64 = kani::any();
    let got = fv::round_plain(&a, rc);
    let mut want = a;
    fv::round_reference(&mut want, rc);
    // lane by lane: an array comparison becomes a 200-byte memcmp loop
    for i in 0..25 { assert!(got[i] == want[i]); }
}

#[kani::proof]
#[kani::unwind(10)]
fn fnvrfy_decode_never_panics() {
    let buf: [u8; 8] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 8);
    let mut out = [0u32; 3];
    if let Some(norm) = fv::decode_s2(&buf[..len], &mut out) {
        let mut sum = 0u32;
        for v in out {
            assert!(u64::from(v) < Q);
            let c = if u64::from(v) > Q / 2 { Q as u32 - v } else { v };
            assert!(c <= 840);
            sum += c * c;
        }
        assert_eq!(norm, sum);
    }
}
