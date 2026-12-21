//! The signature decoder against fn-dsa-comm `codec::comp_decode`, exhaustively over what one value's decoding
//! can see.
//!
//! Decoding is a loop whose step reads one value: a sign bit, 7 low bits, then at most 7 bits of unary, so it depends
//! only on the bit alignment (8 cases), the next 16 bits, and whether the buffer ends inside them. This test puts every
//! 16-bit window at every alignment, both in the middle of a signature and at its very end, with valid zero values
//! around it, and requires the same answer as fn-dsa: the same refusal, or the same values and the same squared norm.
//!
//! Run in release: `cargo test --release -p frccr-fnvrfy --test decoder -- --ignored`.

use frccr_fnvrfy as fv;

const COMP: usize = fv::SIG_LEN - 41;

/// Writes `n` bits of `v` (LSB first) at bit `at` of `b`.
fn put(b: &mut [u8], at: usize, v: u32, n: usize) {
    for k in 0..n {
        if v >> k & 1 == 1 { b[(at + k) / 8] |= 1 << ((at + k) % 8); }
    }
}

/// Writes one value of magnitude `m` (sign +) as fn-dsa encodes it: sign bit, 7 low bits, (m >> 7) zeros, a one.
fn value(b: &mut [u8], at: &mut usize, m: u32) {
    put(b, *at + 1, m & 0x7F, 7);
    *at += 8 + (m >> 7) as usize;
    put(b, *at, 1, 1);
    *at += 1;
}

/// A buffer of COMP bytes whose 512th value starts at bit `start`, followed by `window` (`n` bits) and zeros after.
/// The 511 values before it are zeros (9 bits each) and, to reach `start`, some with longer unary parts (magnitudes
/// 128 to 768: 10 to 15 bits).
fn buffer(start: usize, window: u32, n: usize) -> Vec<u8> {
    let mut b = vec![0u8; COMP];
    let mut extra = start - 511 * 9;
    let mut at = 0;
    for _ in 0..511 {
        let k = extra.min(6);
        extra -= k;
        value(&mut b, &mut at, (k as u32) << 7);
    }
    assert_eq!(at, start);
    put(&mut b, at, window, n);
    b
}
fn ours(b: &[u8]) -> Option<(Vec<i32>, u32)> {
    let mut out = [0u32; fv::N];
    let norm = fv::decode_s2(b, &mut out)?;
    let v = out.iter().map(|&x| if x > fv::Q / 2 { x as i32 - fv::Q as i32 } else { x as i32 }).collect();
    Some((v, norm))
}

fn theirs(b: &[u8]) -> Option<(Vec<i32>, u32)> {
    let mut s = [0i16; fv::N];
    if !fn_dsa_comm::codec::comp_decode(b, &mut s) { return None; }
    let norm = s.iter().map(|&x| (i32::from(x) * i32::from(x)) as u32).sum();
    Some((s.iter().map(|&x| i32::from(x)).collect(), norm))
}

#[test]
#[ignore = "655,358 decodes: run in release"]
fn every_window_at_every_alignment_decodes_as_fn_dsa_decodes_it() {
    let (mut same, mut accepted) = (0u32, 0u32);
    let mut check = |b: &[u8], what: &dyn Fn() -> String| {
        let (o, t) = (ours(b), theirs(b));
        assert_eq!(o, t, "{}", what());
        same += 1;
        accepted += u32::from(o.is_some());
    };
    // the last value in the middle of the buffer, at each of the 8 bit alignments, every 16-bit window
    for start in 511 * 9..511 * 9 + 8 {
        for w in 0..=u16::MAX as u32 { check(&buffer(start, w, 16), &|| format!("start {start}, window {w:#06x}")); }
    }
    // the last value at the end of the buffer with r = 1 to 16 bits left: every r-bit window (running out of bits)
    for r in 1..=16 {
        for w in 0..1u32 << r { check(&buffer(COMP * 8 - r, w, r), &|| format!("{r} bits left, window {w:#06x}")); }
    }
    // both answers occur: the test does not pass on refusals alone
    assert!(accepted > 1000 && accepted < same, "{accepted} accepted of {same}");
    eprintln!("{same} buffers, {accepted} accepted by both");
}
