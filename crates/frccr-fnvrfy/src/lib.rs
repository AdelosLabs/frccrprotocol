//! FN-DSA-512 (Falcon-512) signature verification, written for the Solana VM.
//!
//! It gives the answer of fn-dsa-vrfy 0.4.0 (T. Pornin), `VerifyingKey512::decode` then `verify` with
//! `DOMAIN_NONE` and `HASH_ID_RAW`: the library our signer (frccr-falcon) uses, for every input, valid or not
//! (tests/differential.rs holds it to that). The steps are those of that library's `verify_inner`:
//!
//! 1. hpk = SHAKE256(pk), 64 bytes; mu = SHAKE256(hpk || 0x00 || 0x00 || msg), 64 bytes (raw message, empty
//!    context);
//! 2. c = HashToPoint(nonce || mu): 512 values mod q from SHAKE256, two bytes each, little-endian, rejecting those
//!    at or above 5q;
//! 3. s2 from the compressed signature; s1 = c - s2 * h in Z_q[X]/(X^512 + 1), the product taken through the NTT
//!    (the public key is encoded already in NTT form);
//! 4. accept when every coefficient of s1 lies in [-840, 840] and |s1|^2 + |s2|^2 <= 34,034,726, with s2 not zero.
//!
//! What differs is only how the work is done. The Solana VM charges one unit per instruction, a multiply and a
//! remainder included, so arithmetic mod q is a product and a `%` instead of Montgomery multiplication, the sponge
//! moves eight bytes per lane operation instead of one, and the signature is decoded straight into its residues
//! with its norm summed on the way.
//!
//! There are no secrets here: everything verified is public, so nothing needs constant time.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
use alloc::boxed::Box;

mod keccak;
pub use keccak::{permute, permute_reference, round_plain, round_reference, Shake256, RATE as RATE_BYTES};

/// The modulus: q = 12289 = 12 * 1024 + 1, prime, so Z_q has the 2048-th roots of unity the NTT of degree 512 needs.
pub const Q: u32 = 12289;
/// Degree of the ring Z_q[X]/(X^N + 1), N = 2^9.
pub const N: usize = 512;
const LOGN: u32 = 9;
/// Encoded public key: a header byte (0x00 | logn) then 512 values of 14 bits.
pub const PK_LEN: usize = 1 + 14 * N / 8;
/// Encoded signature of fn-dsa 0.4.0 for degree 512: a header byte (0x30 | logn), a 40-byte nonce, then s2
/// compressed and padded with zeros to the fixed length.
pub const SIG_LEN: usize = 666;
/// Largest coefficient allowed in s1 or s2 (fn-dsa-comm `codec::B_INF`).
const B_INF: i32 = 840;
/// The bound on |(s1, s2)|^2 for degree 512 (fn-dsa-comm `mq::SQBETA[9]`).
const SQBETA: u32 = 34_034_726;

/// A primitive 2048-th root of unity mod q: 7^1024 = -1 (mod 12289), the generator of fn-dsa's and Falcon's NTT.
const G: u32 = 7;

const fn pow_mod(mut b: u32, mut e: u32) -> u32 {
    let mut r = 1u64;
    let mut b64 = b as u64 % Q as u64;
    while e > 0 {
        if e & 1 == 1 { r = r * b64 % Q as u64; }
        b64 = b64 * b64 % Q as u64;
        e >>= 1;
    }
    b = r as u32;
    b
}

/// The ten-bit bit reversal that orders the NTT's twiddles.
const fn rev10(k: u32) -> u32 { k.reverse_bits() >> 22 }

/// Twiddles: W[k] = g^rev10(k) and IW[k] = g^-rev10(k), mod q (fn-dsa's GM and iGM without their Montgomery
/// factors). Indices below 512 are all degree 512 uses.
const W: [u16; N] = twiddles(G);
const IW: [u16; N] = twiddles(pow_mod(G, 2047));

const fn twiddles(g: u32) -> [u16; N] {
    let mut t = [0u16; N];
    let mut k = 0;
    while k < N { t[k] = pow_mod(g, rev10(k as u32)) as u16; k += 1; }
    t
}

/// 1/512 mod q: the scale the inverse NTT leaves out, applied once in the pointwise product.
const N_INV: u64 = pow_mod(N as u32, Q - 2) as u64;

/// Forward NTT in place (Cooley-Tukey, the order of fn-dsa-comm `mqpoly_int_to_NTT`).
///
/// The VM computes in 64 bits at no extra cost, so only the twiddle product is reduced: each level adds at most q
/// to a value, and inputs below q leave outputs below 10q (a product with a twiddle stays far below 2^64). The
/// first level runs alone, then levels go two at a time, so each value is loaded and stored once per pair.
pub fn ntt(a: &mut [u32; N]) {
    // level 1: one block, twiddle W[1]
    let s = u64::from(W[1]);
    let (lo, hi) = a.split_at_mut(N / 2);
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let (u, v) = fwd2(u64::from(*x), u64::from(*y), s);
        (*x, *y) = (u as u32, v as u32);
    }
    // levels (2, 3), (4, 5), (6, 7), (8, 9): m blocks of t values, each split in quarters
    let mut m = 2;
    while m < N {
        let t = N / m;
        let q4 = t / 4;
        for (i, blk) in a.chunks_exact_mut(t).enumerate() {
            let s1 = u64::from(W[m + i]);
            let (s2a, s2b) = (u64::from(W[2 * m + 2 * i]), u64::from(W[2 * m + 2 * i + 1]));
            let (h0, h1) = blk.split_at_mut(2 * q4);
            let (p0, p1) = h0.split_at_mut(q4);
            let (p2, p3) = h1.split_at_mut(q4);
            for (((a0, a1), a2), a3) in p0.iter_mut().zip(p1.iter_mut()).zip(p2.iter_mut()).zip(p3.iter_mut()) {
                let [b0, b1, b2, b3] = fwd4([u64::from(*a0), u64::from(*a1), u64::from(*a2), u64::from(*a3)], s1, s2a, s2b);
                (*a0, *a1, *a2, *a3) = (b0 as u32, b1 as u32, b2 as u32, b3 as u32);
            }
        }
        m *= 4;
    }
}

/// Inverse NTT in place (Gentleman-Sande, the order of fn-dsa-comm `mqpoly_NTT_to_int`), without the final 1/512.
///
/// Sums are left unreduced and differences are reduced with the twiddle product: inputs below q leave outputs
/// below `INTT_BOUND` = 512q. Levels go two at a time, then the last one alone.
pub fn intt_unscaled(a: &mut [u32; N]) {
    // levels hm = (256, 128), (64, 32), (16, 8), (4, 2): blocks of 4t, quarters of t
    let mut hm = N / 2;
    let mut t = 1;
    while hm >= 2 {
        for (b, blk) in a.chunks_exact_mut(4 * t).enumerate() {
            let (s1a, s1b) = (u64::from(IW[hm + 2 * b]), u64::from(IW[hm + 2 * b + 1]));
            let s2 = u64::from(IW[hm / 2 + b]);
            let (h0, h1) = blk.split_at_mut(2 * t);
            let (p0, p1) = h0.split_at_mut(t);
            let (p2, p3) = h1.split_at_mut(t);
            for (((a0, a1), a2), a3) in p0.iter_mut().zip(p1.iter_mut()).zip(p2.iter_mut()).zip(p3.iter_mut()) {
                let [b0, b1, b2, b3] = inv4([u64::from(*a0), u64::from(*a1), u64::from(*a2), u64::from(*a3)], s1a, s1b, s2);
                (*a0, *a1, *a2, *a3) = (b0 as u32, b1 as u32, b2 as u32, b3 as u32);
            }
        }
        hm /= 4;
        t *= 4;
    }
    // level hm = 1: one block, twiddle IW[1]
    let s = u64::from(IW[1]);
    let (lo, hi) = a.split_at_mut(N / 2);
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let (u, v) = inv2(u64::from(*x), u64::from(*y), s);
        (*x, *y) = (u as u32, v as u32);
    }
}

// The butterflies, one function each so that the Kani harnesses in crates/frccr-kani (fnvrfy_*) check exactly the
// code the transforms run. For twiddles below q, each harness proves: no step wraps; every output equals the
// butterfly's formula mod q; and the bound below, which the passes chain into the bounds `ntt` and `intt_unscaled` state.

/// Forward, one level: (x + s y, x - s y) mod q. Inputs below q give outputs below 2q.
#[inline(always)]
pub fn fwd2(x: u64, y: u64, s: u64) -> (u64, u64) {
    let t = ml(y, s) % Q64;
    (ad(x, t), sb(ad(x, Q64), t))
}

/// Forward, two levels: (a0, a2) and (a1, a3) with s1, then (y0, y1) with s2a and (y2, y3) with s2b. Inputs below B,
/// with B at most 8q, give outputs below B + 2q.
#[inline(always)]
pub fn fwd4(a: [u64; 4], s1: u64, s2a: u64, s2b: u64) -> [u64; 4] {
    let (x2, x3) = (ml(a[2], s1) % Q64, ml(a[3], s1) % Q64);
    let (y0, y2) = (ad(a[0], x2), sb(ad(a[0], Q64), x2));
    let (y1, y3) = (ad(a[1], x3), sb(ad(a[1], Q64), x3));
    let (z1, z3) = (ml(y1, s2a) % Q64, ml(y3, s2b) % Q64);
    [ad(y0, z1), sb(ad(y0, Q64), z1), ad(y2, z3), sb(ad(y2, Q64), z3)]
}

/// Inverse, two levels: (a0, a1) with s1a and (a2, a3) with s1b, then (y0, y2) and (y1, y3) with s2; a sum stays
/// unreduced, a difference is reduced with its product. Inputs below B, with B at most 64q, give outputs below 4B.
#[inline(always)]
pub fn inv4(a: [u64; 4], s1a: u64, s1b: u64, s2: u64) -> [u64; 4] {
    let (y0, y1) = (ad(a[0], a[1]), ml(sb(ad(a[0], INTT_BOUND), a[1]), s1a) % Q64);
    let (y2, y3) = (ad(a[2], a[3]), ml(sb(ad(a[2], INTT_BOUND), a[3]), s1b) % Q64);
    [ad(y0, y2), ad(y1, y3), ml(sb(ad(y0, INTT_BOUND), y2), s2) % Q64, ml(sb(ad(y1, INTT_BOUND), y3), s2) % Q64]
}

/// Inverse, one level: (x + y, (x - y) s) mod q. Inputs below 256q give outputs below 512q and q.
#[inline(always)]
pub fn inv2(x: u64, y: u64, s: u64) -> (u64, u64) {
    (ad(x, y), ml(sb(ad(x, INTT_BOUND), y), s) % Q64)
}

/// The pointwise product in the NTT domain: each value of `s2` (below 10q, as `ntt` leaves it) times the prepared
/// key's value (h times 1/512, a little-endian u16), reduced mod q. `h` is `2 * N` bytes.
pub fn pointwise(s2: &mut [u32; N], h: &[u8]) {
    for (x, h) in s2.iter_mut().zip(h.chunks_exact(2)) {
        // below 10q times below 2^16
        let h = u64::from(h[0]) | u64::from(h[1]) << 8;
        *x = (ml(u64::from(*x), h) % Q64) as u32;
    }
}

const Q64: u64 = Q as u64;
/// Wrapping add and subtract for the hot loops. The release profile turns on overflow checks, which add a compare
/// and a branch to every `+` and `-`; here every value is bounded far below 2^64 (the bound is stated at each use and
/// tests/differential.rs checks the results), so the checks cannot fire and only cost compute.
#[inline(always)]
fn ad(a: u64, b: u64) -> u64 { a.wrapping_add(b) }
#[inline(always)]
fn sb(a: u64, b: u64) -> u64 { a.wrapping_sub(b) }
#[inline(always)]
fn ml(a: u64, b: u64) -> u64 { a.wrapping_mul(b) }


/// A bound on every value inside `intt_unscaled` with inputs below q (a sum at most doubles each of 9 levels), and
/// a multiple of q, so adding it before a subtraction changes nothing mod q.
pub const INTT_BOUND: u64 = (N as u64) * Q64;

/// Bytes in a prepared key: h as 512 little-endian u16 values, then hpk (64 bytes).
pub const PREPARED_LEN: usize = 2 * N + 64;

/// The prepared form of an encoded public key, or None for a key fn-dsa-vrfy refuses (`decode_inner` for degree
/// 512: header 0x09 and every 14-bit value below q).
///
/// It holds what verification needs and nothing to work out: h in NTT form (as encoded) times 1/512, the scale the
/// inverse NTT leaves out, each below q; and hpk = SHAKE256(pk). The program receives this form and checks its hash
/// against the one the owner granted, so a payment pays for neither the decoding nor the 7 Keccak permutations of
/// hpk. Whoever prepares the key is the owner's wallet: any other bytes under the granted hash are the owner's own
/// choice, and verification against them is still FN-DSA's check with that h and that hpk.
pub fn prepare(pk: &[u8]) -> Option<[u8; PREPARED_LEN]> {
    let (&head, body) = pk.split_first()?;
    if pk.len() != PK_LEN || head != LOGN as u8 { return None; }
    let mut out = [0u8; PREPARED_LEN];
    let (hb, hpk) = out.split_at_mut(2 * N);
    // four values in each seven bytes, little-endian
    for (four, seven) in hb.chunks_exact_mut(8).zip(body.chunks_exact(7)) {
        let mut w = [0u8; 8];
        w[..7].copy_from_slice(seven);
        let x = u64::from_le_bytes(w);
        for (n, v) in four.chunks_exact_mut(2).enumerate() {
            let c = (x >> (14 * n)) & 0x3FFF;
            if c >= Q64 { return None; }
            v.copy_from_slice(&((c * N_INV % Q64) as u16).to_le_bytes());
        }
    }
    let mut sh = Shake256::new();
    sh.absorb(pk);
    hpk.copy_from_slice(&sh.finish().bytes64());
    Some(out)
}

/// A prepared key read in place (no copy): h's bytes and hpk.
pub struct Prepared<'a> { h: &'a [u8], hpk: &'a [u8] }

impl<'a> Prepared<'a> {
    /// The view of `b`, which must be `PREPARED_LEN` bytes.
    pub fn from_bytes(b: &'a [u8]) -> Option<Self> {
        if b.len() != PREPARED_LEN { return None; }
        let (h, hpk) = b.split_at(2 * N);
        Some(Prepared { h, hpk })
    }
}

/// Trailing zeros of a 7-bit value, and 7 for zero.
const TZ7: [u8; 128] = {
    let mut t = [7u8; 128];
    let mut v = 1;
    while v < 128 { t[v] = (v as u32).trailing_zeros() as u8; v += 1; }
    t
};

/// fn-dsa-comm `codec::comp_decode` for 512 values, writing each as a residue mod q and returning |s2|^2, or None
/// for any encoding fn-dsa refuses: a value above 840, a "-0", running out of bits, or a non-zero bit after the
/// last value.
///
/// Bits are read least significant first, as fn-dsa reads them: per value, a sign bit, the 7 low bits of the
/// magnitude, then the high bits in unary (zeros closed by a one). A magnitude of at most 840 has at most six
/// zeros there, so seven unread zeros already mean a refusal, and a table gives the count.
#[doc(hidden)]
pub fn decode_s2<const C: usize>(d: &[u8], out: &mut [u32; C]) -> Option<u32> {
    let mut acc: u64 = 0;
    let mut acc_len: u64 = 0;
    let mut next = d.iter();
    let mut norm: u64 = 0;
    for v in out.iter_mut() {
        // a value takes at most 15 bits; top up a byte at a time while room is left in 64 bits
        if acc_len < 15 {
            while acc_len <= 56 {
                let Some(&b) = next.next() else { break };
                acc |= u64::from(b) << acc_len;
                acc_len = ad(acc_len, 8);
            }
            if acc_len < 9 { return None; }
        }
        let low = acc & 0xFF;
        acc >>= 8;
        // acc_len <= 64 and tz <= 6 here, so none of these wrap
        let tz = u64::from(TZ7[(acc & 0x7F) as usize]);
        if tz == 7 || ad(tz, 9) > acc_len { return None; }
        let m = ad(low >> 1, tz << 7);
        acc >>= ad(tz, 1);
        acc_len = sb(acc_len, ad(tz, 9));
        if m > B_INF as u64 { return None; }
        let neg = low & 1 == 1;
        if neg && m == 0 { return None; }
        // m <= 840: 512 squares stay below 2^29
        norm = ad(norm, ml(m, m));
        *v = (if neg { sb(Q64, m) } else { m }) as u32;
    }
    if acc != 0 || next.any(|&b| b != 0) { return None; }
    Some(norm as u32)
}

/// Verify `sig` on `msg` under a prepared key. For `prepare(pk)` this is the answer of fn-dsa-vrfy 0.4.0 for `pk`.
pub fn verify(key: &Prepared, sig: &[u8], msg: &[u8]) -> bool { verify_probed(key, sig, msg, |_| {}) }

/// `verify`, calling `probe` with a step name after each step (profiling; `verify` passes a no-op).
pub fn verify_probed(key: &Prepared, sig: &[u8], msg: &[u8], mut probe: impl FnMut(&'static str)) -> bool {
    if sig.len() != SIG_LEN || sig[0] != 0x30 | LOGN as u8 { return false; }
    let (nonce, comp) = sig[1..].split_at(40);

    // s2, decoded straight into residues, and its norm
    let mut t = Box::new([[0u32; N]; 2]);
    let [c, s2] = &mut *t;
    let Some(norm2) = decode_s2(comp, s2) else { return false };
    probe("decode sig");

    // mu, then c = HashToPoint(nonce || mu)
    let mut sh = Shake256::new();
    sh.absorb(key.hpk);
    sh.absorb(&[0, 0]);
    sh.absorb(msg);
    let mu = sh.finish().bytes64();
    probe("mu");
    let mut sh = Shake256::new();
    sh.absorb(nonce);
    sh.absorb(&mu);
    let mut out = sh.finish();
    let mut i = 0;
    while i < N {
        let lane = out.lane();
        for k in 0..4 {
            let w = ((lane >> (16 * k)) & 0xFFFF) as u32;
            if w < 5 * Q && i < N { c[i] = w % Q; i += 1; }
        }
    }

    probe("hash to point");
    // s2 * h through the NTT (h carries the inverse transform's 1/512)
    ntt(s2);
    probe("ntt");
    pointwise(s2, key.h);
    probe("pointwise");
    intt_unscaled(s2);
    probe("inverse ntt");

    // s1 = c - s2 h, centred to (-q/2, q/2]; every coefficient within B_INF, then the joint norm
    // c below q and p below INTT_BOUND, so x is c - p mod q; |y| <= 840 for each of 512, so the sum stays below 2^29
    let mut norm1: u64 = 0;
    for (&cv, &p) in c.iter().zip(s2.iter()) {
        let x = sb(ad(u64::from(cv), INTT_BOUND), u64::from(p)) % Q64;
        // |y| = min(x, q - x); x within B_INF of 0 or of q
        let y = if x > Q64 / 2 { sb(Q64, x) } else { x };
        if y > B_INF as u64 { return false; }
        norm1 = ad(norm1, ml(y, y));
    }
    // fn-dsa writes this as norm1 < -norm2 (mod 2^32), which with both norms below 2^31 means only norm2 != 0
    norm2 != 0 && ad(norm1, u64::from(norm2)) <= u64::from(SQBETA)
}

/// `prepare` then `verify`: the full check from an encoded key.
pub fn verify_pk(pk: &[u8], sig: &[u8], msg: &[u8]) -> bool {
    prepare(pk).is_some_and(|p| Prepared::from_bytes(&p).is_some_and(|k| verify(&k, sig, msg)))
}
