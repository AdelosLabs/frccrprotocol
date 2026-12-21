//! Fuzzing the banded attempt tree (docs/SKEWED-TREE.md). Every input must leave these true:
//!   1. `slot` and `path_len` are total: any (j, n) returns, Some exactly when 1 <= n <= MAX_HEIGHT and j < 2^n, with
//!      the length the spec gives (2b + 1 in band b, n for the tail).
//!   2. The verifier never panics and accepts no path but one of exactly that length.
//!   3. The context-level verifier and the in-place one the programs use agree on every input.
//!   4. On an honest tree, every attempt's path proves the root, and changing one byte of the path, the head or the
//!      attempt index proves something else.
#![no_main]

use frccr_core::{banded, flat, Ctx, Digest, MAX_HEIGHT};
use libfuzzer_sys::fuzz_target;

const N: usize = core::mem::size_of::<Digest>(); // 48: values are 384-bit

fn id32(seed: &[u8], tag: u8) -> [u8; 32] { let d = digest(seed, tag, 0); let mut o = [0u8; 32]; o.copy_from_slice(&d[..32]); o }

fn digest(seed: &[u8], tag: u8, k: u32) -> Digest { flat::h(b"fuzz.leaf\0", &[seed, &[tag], &k.to_le_bytes()]) }

fn spec_len(j: u32, n: u8) -> Option<usize> {
    if n == 0 || n > MAX_HEIGHT || u64::from(j) >= 1u64 << n { return None; } // a cell has at least two attempts
    if u64::from(j) == (1u64 << n) - 1 { return Some(usize::from(n)); }
    let b = 63 - (u64::from(j) + 1).leading_zeros(); // band: 2^b - 1 <= j < 2^(b+1) - 1
    Some(2 * b as usize + 1)
}

fuzz_target!(|data: &[u8]| {
    if data.len() < 8 { return; }
    let (head, rest) = data.split_at(8);
    let n_any = head[0];
    let j_any = u32::from_le_bytes([head[1], head[2], head[3], head[4]]);
    let count = usize::from(head[5] % 48);
    let flip = head[6];
    let n = 1 + head[7] % 8; // 1..=8: valid, and small enough to build a tree every run

    // 1. totality and the spec's lengths
    assert_eq!(banded::path_len(j_any, n_any), spec_len(j_any, n_any));
    assert_eq!(banded::slot(j_any, n_any).is_some(), spec_len(j_any, n_any).is_some());

    // 2 and 3. arbitrary paths against both verifiers
    let path: Vec<Digest> = rest.chunks_exact(N).take(count)
        .map(|c| { let mut d = [0u8; N]; d.copy_from_slice(c); d }).collect();
    let ctx = Ctx { params_hash: digest(rest, 0, 0), cluster: id32(rest, 1), program: id32(rest, 2),
        label: id32(rest, 3), epoch: j_any.rotate_left(7), track: head[6] & 1, i: u64::from(j_any) << 3, j: j_any };
    let hd = digest(rest, 4, j_any);
    let a = frccr_core::banded_root_from_path(&ctx, &hd, &path, n_any);
    let b = flat::banded_root_from_path(&flat::CtxBytes::new(&ctx), &hd, &path, n_any);
    assert_eq!(a, b);
    if banded::path_len(j_any, n_any) != Some(path.len()) { assert!(a.is_none()); }

    // 4. an honest tree
    let cell = digest(rest, 5, 0);
    let leaf_at = |k: u32| digest(rest, 6, k);
    assert!(banded::Tree::build(&cell, 0, leaf_at).is_none());
    let tree = banded::Tree::build(&cell, n, leaf_at).expect("1 <= n <= 8 always builds");
    let root = tree.root().expect("a built tree has a root");
    let attempts = 1u32 << n;
    let j = j_any % attempts;
    let p = tree.path(j).expect("in range");
    assert_eq!(Some(p.len()), banded::path_len(j, n));
    assert_eq!(banded::root_from_path(&cell, j, &leaf_at(j), &p, n), Some(root));
    assert_eq!(tree.path(attempts), None);

    // one byte changed anywhere in the path proves another root
    if !p.is_empty() {
        let at = usize::from(flip) % (p.len() * N);
        let mut q = p.clone();
        q[at / N][at % N] ^= 1 | (flip >> 1);
        assert_ne!(banded::root_from_path(&cell, j, &leaf_at(j), &q, n), Some(root));
    }
    // another head, or another attempt's index with this path, proves another root
    let mut other = leaf_at(j);
    other[usize::from(flip) % N] ^= 0x80;
    assert_ne!(banded::root_from_path(&cell, j, &other, &p, n), Some(root));
    for k in 0..attempts {
        if k != j && banded::path_len(k, n) == Some(p.len()) {
            assert_ne!(banded::root_from_path(&cell, k, &leaf_at(j), &p, n), Some(root));
        }
    }
});
