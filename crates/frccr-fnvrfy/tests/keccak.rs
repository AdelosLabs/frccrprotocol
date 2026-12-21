//! The written-out permutation against the loop form of FIPS 202, and SHAKE256 against fn-dsa's own sponge.

use frccr_fnvrfy::{permute, permute_reference, Shake256};

fn xorshift(x: &mut u64) -> u64 { *x ^= *x << 13; *x ^= *x >> 7; *x ^= *x << 17; *x }

#[test]
fn permute_matches_the_loop_form() {
    let mut r = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..2000 {
        let mut a = [0u64; 25];
        for v in a.iter_mut() { *v = xorshift(&mut r); }
        let mut b = a;
        permute(&mut a);
        permute_reference(&mut b);
        assert_eq!(a, b);
    }
    // FIPS 202 known answer: Keccak-f[1600] of the zero state, first lane
    let mut z = [0u64; 25];
    permute(&mut z);
    assert_eq!(z[0], 0xF1258F7940E1DDE7);
}

#[test]
fn shake256_matches_fn_dsa() {
    use fn_dsa_comm::shake::SHAKE256;
    let mut r = 7u64;
    for len in [0usize, 1, 7, 8, 9, 135, 136, 137, 271, 272, 897, 1000] {
        let data: Vec<u8> = (0..len).map(|_| xorshift(&mut r) as u8).collect();
        let mut ours = Shake256::new();
        // split the input unevenly to exercise byte and lane absorption
        let cut = len / 3;
        ours.absorb(&data[..cut]);
        ours.absorb(&data[cut..]);
        let mut sq = ours.finish();
        let mut got = Vec::new();
        for _ in 0..40 { got.extend_from_slice(&sq.lane().to_le_bytes()); }
        let mut theirs = SHAKE256::new();
        theirs.inject(&data);
        theirs.flip();
        let mut want = vec![0u8; got.len()];
        theirs.extract(&mut want);
        assert_eq!(got, want, "length {len}");
    }
}
