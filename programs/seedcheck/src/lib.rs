//! Measurement only, never deployed: what it costs on chain to check that a revealed 32-byte seed k is the seed of an
//! Ed25519 address A, as the late-enrollment idea needs (docs/idea-seed-reveal-enrollment.md).
//!
//! RFC 8032, Section 5.1.5: h = SHA-512(k); a = h[0..32] with bits 0, 1, 2 and 255 cleared and bit 254 set; A = [a]B.
//! The curve syscall takes only canonical scalars (below the group order l), and [a]B = [a mod l]B because B has
//! order l, so the program reduces a first. Instruction data: k [32] || A [32]. Logs "seed matches" or fails.

// solana-curve25519 marks its syscall wrappers as Agave's unstable API; a production program must track that.
#![allow(deprecated)]

use solana_account_info::AccountInfo;
use solana_curve25519::edwards::{multiply_edwards, PodEdwardsPoint};
use solana_curve25519::scalar::PodScalar;
use solana_program_error::{ProgramError, ProgramResult};
use solana_pubkey::Pubkey;
use sha2::{Digest, Sha512};

solana_program_entrypoint::entrypoint!(process);

/// The Ed25519 base point B, compressed (RFC 8032, Section 5.1).
const BASE: [u8; 32] = [
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
];

/// The group order l = 2^252 + 27742317777372353535851937790883648493, as four little-endian 64-bit limbs.
const L: [u64; 4] = [0x5812631a5cf5d3ed, 0x14def9dea2f79cd6, 0x0000000000000000, 0x1000000000000000];

fn limbs(x: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap()))
}

fn geq(a: &[u64; 4], b: &[u64; 4]) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] { return a[i] > b[i]; }
    }
    true
}

fn sub(a: &mut [u64; 4], b: &[u64; 4]) {
    let mut borrow = 0u64;
    for i in 0..4 {
        let (d, b1) = a[i].overflowing_sub(b[i]);
        let (d, b2) = d.overflowing_sub(borrow);
        a[i] = d;
        borrow = (b1 | b2) as u64;
    }
}

/// a mod l for a clamped scalar (a < 2^255 < 8l): at most seven subtractions. Public data only, so a
/// data-dependent loop is fine here; a wallet doing this with a secret would need a constant-time reduction.
fn reduce(a: &[u8; 32]) -> [u8; 32] {
    let mut x = limbs(a);
    while geq(&x, &L) { sub(&mut x, &L); }
    let mut o = [0u8; 32];
    for i in 0..4 { o[8 * i..8 * i + 8].copy_from_slice(&x[i].to_le_bytes()); }
    o
}

fn process(_program_id: &Pubkey, _accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let (k, addr): (&[u8; 32], &[u8; 32]) = match data {
        [k @ .., ] if k.len() == 64 => (k[..32].try_into().unwrap(), k[32..].try_into().unwrap()),
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    let h = Sha512::digest(k);
    let mut a: [u8; 32] = h[..32].try_into().unwrap();
    a[0] &= 248;
    a[31] &= 127;
    a[31] |= 64;
    let p = multiply_edwards(&PodScalar(reduce(&a)), &PodEdwardsPoint(BASE)).ok_or(ProgramError::Custom(1))?;
    if &p.0 != addr { return Err(ProgramError::Custom(2)); }
    solana_msg::msg!("seed matches");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unhex(s: &str) -> [u8; 32] { core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()) }

    /// RFC 8032, Section 7.1, TEST 1.
    #[test]
    fn rfc8032_test1_seed_gives_its_address() {
        let k = unhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60");
        let a = unhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let mut data = k.to_vec();
        data.extend_from_slice(&a);
        assert!(process(&Pubkey::default(), &[], &data).is_ok());
        data[0] ^= 1;
        assert_eq!(process(&Pubkey::default(), &[], &data), Err(ProgramError::Custom(2)));
    }

    #[test]
    fn reduce_is_mod_l() {
        let mut l = [0u8; 32];
        for i in 0..4 { l[8 * i..8 * i + 8].copy_from_slice(&L[i].to_le_bytes()); }
        assert_eq!(reduce(&l), [0u8; 32]);
        let mut top = [0xffu8; 32];
        top[31] = 0x7f; // 2^255 - 1, above any clamped scalar
        let r = limbs(&reduce(&top));
        assert!(!geq(&r, &L));
    }
}
