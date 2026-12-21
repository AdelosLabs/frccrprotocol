//! Split recovery shares (docs/GUARD.md section 5): Shamir's scheme over GF(2^8), byte by byte.
//!
//! Any `k` of the `n` shares rebuild the secret; any `k - 1` say nothing about it, with no computational assumption,
//! so the scheme is as safe against a quantum computer as against anything else. Arithmetic is branch-free and uses
//! no tables, so the time taken does not depend on the secret. Shares and intermediate values are wiped on drop.
//!
//! The scheme does not detect a wrong or altered share: the caller checks a rebuilt key against the account (its label)
//! before using it.

use zeroize::Zeroize;

/// One share: its x coordinate (1 to 255) and one y byte per secret byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Share { pub x: u8, pub y: Vec<u8> }

impl Drop for Share { fn drop(&mut self) { self.y.zeroize(); self.x = 0; } }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharesError { BadThreshold, TooFew, DuplicateX, Ragged }

/// Multiply in GF(2^8) with the AES polynomial x^8 + x^4 + x^3 + x + 1, without branches on the operands.
fn mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        p ^= a & 0u8.wrapping_sub(b & 1);
        let hi = 0u8.wrapping_sub(a >> 7);
        a = (a << 1) ^ (0x1b & hi);
        b >>= 1;
    }
    p
}

/// The inverse as a^254, the same steps for every a (0 maps to 0, which is never asked for).
fn inv(a: u8) -> u8 {
    let mut r = 1u8;
    let mut x = a;
    for bit in 0..8 { if (254u8 >> bit) & 1 == 1 { r = mul(r, x); } x = mul(x, x); }
    r
}

/// Split `secret` into `n` shares, any `k` of which rebuild it. `fill` must fill its buffer from a CSPRNG.
pub fn split(secret: &[u8], k: u8, n: u8, mut fill: impl FnMut(&mut [u8])) -> Result<Vec<Share>, SharesError> {
    if k < 2 || k > n { return Err(SharesError::BadThreshold); }
    let mut coeffs = vec![0u8; (k as usize - 1) * secret.len()];
    fill(&mut coeffs);
    let shares = (1..=n).map(|x| {
        let y = secret.iter().enumerate().map(|(b, s)| {
            // Horner: s + c1 x + c2 x^2 + ... with this byte's coefficients
            let mut acc = 0u8;
            for c in (0..k as usize - 1).rev() { acc = mul(acc, x) ^ coeffs[c * secret.len() + b]; }
            mul(acc, x) ^ s
        }).collect();
        Share { x, y }
    }).collect();
    coeffs.zeroize();
    Ok(shares)
}

/// Rebuild the secret from at least `k` distinct shares (Lagrange interpolation at x = 0). With fewer than `k` the result
/// is some other value, never an error: the caller checks the rebuilt key.
pub fn combine(shares: &[Share]) -> Result<Vec<u8>, SharesError> {
    if shares.len() < 2 { return Err(SharesError::TooFew); }
    let len = shares[0].y.len();
    if shares.iter().any(|s| s.y.len() != len || s.x == 0) { return Err(SharesError::Ragged); }
    for (a, s) in shares.iter().enumerate() { if shares[..a].iter().any(|t| t.x == s.x) { return Err(SharesError::DuplicateX); } }
    let mut out = vec![0u8; len];
    // the result is the secret: the caller owns it and wipes it
    for (a, s) in shares.iter().enumerate() {
        // basis at 0: prod over the others of x_b / (x_b - x_a), where minus is xor
        let mut num = 1u8; let mut den = 1u8;
        for (b, t) in shares.iter().enumerate() { if a != b { num = mul(num, t.x); den = mul(den, t.x ^ s.x); } }
        let l = mul(num, inv(den));
        for (o, y) in out.iter_mut().zip(&s.y) { *o ^= mul(*y, l); }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng(seed: u64) -> impl FnMut(&mut [u8]) {
        let mut s = seed;
        move |b: &mut [u8]| for x in b.iter_mut() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; *x = s as u8; }
    }

    #[test]
    fn field() {
        for a in 1..=255u8 { assert_eq!(mul(a, inv(a)), 1); assert_eq!(mul(a, 1), a); assert_eq!(mul(a, 0), 0); }
        assert_eq!(mul(0x57, 0x83), 0xc1); // FIPS-197 section 4.2
    }

    #[test]
    fn any_k_of_n_rebuild() {
        let secret: Vec<u8> = (0..64).map(|k| (k * 37 + 5) as u8).collect();
        let shares = split(&secret, 3, 5, rng(7)).unwrap();
        for a in 0..5 { for b in a + 1..5 { for c in b + 1..5 {
            let sub = [shares[a].clone(), shares[b].clone(), shares[c].clone()];
            assert_eq!(combine(&sub).unwrap(), secret);
        } } }
        assert_eq!(combine(&shares).unwrap(), secret);
        assert_ne!(combine(&shares[..2]).unwrap(), secret);
        assert_eq!(combine(&[shares[0].clone(), shares[0].clone()]), Err(SharesError::DuplicateX));
        assert_eq!(split(&secret, 1, 3, rng(1)).unwrap_err(), SharesError::BadThreshold);
        assert_eq!(split(&secret, 4, 3, rng(1)).unwrap_err(), SharesError::BadThreshold);
    }

    #[test]
    fn fewer_than_k_shares_fit_every_secret() {
        // with k = 2, one share is consistent with every value of a secret byte: for any guess s, some line through
        // (0, s) and the share exists. Check it the direct way: each y value is reached by exactly one slope.
        for x in 1..=255u8 { for s in 0..=255u8 {
            let ys: std::collections::HashSet<u8> = (0..=255u8).map(|c| mul(c, x) ^ s).collect();
            assert_eq!(ys.len(), 256);
        } }
    }
}
