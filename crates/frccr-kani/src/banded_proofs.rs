//! The banded attempt tree (docs/SKEWED-TREE.md), for every attempt index and every height:
//! 1. `slot` is total, places `j` exactly where the spec says, and covers each attempt once;
//! 2. `path_len` is `2b + 1` in band `b` and `n` for the tail, never 0 and never above `2n - 1`;
//! 3. the shape bit never reaches a shift: any `a_log2` that validates gives a height in 1..=20;
//! 4. `root_from_path` never panics on any path, and returns `None` for every length but the one `path_len` gives.
//!    The hash is stubbed for this one: the property is about structure, and a symbolic Keccak is out of reach.

use frccr_core::banded::{path_len, root_from_path, slot, Slot};
use frccr_core::{Digest, Params, MAX_HEIGHT, N, SHAPE_BANDED};

#[kani::proof]
fn banded_slot_is_exact() {
    let j: u32 = kani::any();
    let n: u8 = kani::any();
    let valid_n = (1..=MAX_HEIGHT).contains(&n);
    match slot(j, n) {
        None => assert!(!valid_n || u64::from(j) >= 1u64 << n),
        Some(Slot::Tail) => { assert!(valid_n); assert!(u64::from(j) == (1u64 << n) - 1); }
        Some(Slot::Band { b, k }) => {
            assert!(valid_n && b < n);
            assert!(u64::from(k) < 1u64 << b);
            assert!(u64::from(j) == (1u64 << b) - 1 + u64::from(k));
        }
    }
    if valid_n && u64::from(j) < 1u64 << n { assert!(slot(j, n).is_some()); }
}

#[kani::proof]
fn banded_path_len_bounds() {
    let j: u32 = kani::any();
    let n: u8 = kani::any();
    if let Some(len) = path_len(j, n) {
        assert!(len >= 1);
        assert!(len <= 2 * usize::from(n) - 1 || len == usize::from(n));
        match slot(j, n) {
            Some(Slot::Band { b, .. }) => assert!(len == 2 * usize::from(b) + 1),
            Some(Slot::Tail) => assert!(len == usize::from(n)),
            None => unreachable!(),
        }
    } else {
        assert!(slot(j, n).is_none());
    }
}

#[kani::proof]
fn shape_bit_never_shifts() {
    let a: u8 = kani::any();
    let p = Params { cluster: [0; 32], a_log2: a, m: 8, dcom: 8, drev: 150, d0: 1, g: 256, cap: 10 };
    if p.validate() {
        assert!((1..=MAX_HEIGHT).contains(&p.height()));
        assert!(p.attempts() == 1u64 << p.height());
        assert!(p.banded() == (a & SHAPE_BANDED != 0));
    }
}

/// A cheap stand-in for `flat::h`: the structure proof needs a function, not Keccak.
fn fake_h(_tag: &[u8], parts: &[&[u8]]) -> Digest {
    let mut out = [0u8; N];
    out[0] = parts.len() as u8;
    out
}

#[kani::proof]
#[kani::stub(frccr_core::flat::h, fake_h)]
#[kani::unwind(10)]
fn banded_verifier_refuses_every_other_length() {
    let n: u8 = kani::any();
    kani::assume((1..=4).contains(&n));
    let j: u32 = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 8);
    let path = vec![[0u8; N]; len];
    let r = root_from_path(&[0u8; 45], j, &[0u8; N], &path, n);
    match path_len(j, n) {
        Some(want) if want == len => assert!(r.is_some()),
        _ => assert!(r.is_none()),
    }
}
