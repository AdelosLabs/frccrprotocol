//! The banded attempt tree (docs/SKEWED-TREE.md). Attempt `j` sits at depth `2b + 1`, where `b = floor(log2(j + 1))`,
//! so attempt 0, which nearly every action uses, carries one path node instead of `n`. Same attempt count, same hash.
//!
//! One verifier serves the program and every wallet. It is total: any input returns a root or `None`, and the path
//! length is checked against `j` before anything is hashed. The lint wall below holds for this whole file.
#![deny(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

use crate::flat::h;
use crate::{Digest, MAX_HEIGHT};

/// Band node: `H(bnode; cell, band, level, index, l, r)`. A distinct tag from the flat tree's `TAG_NODE`.
pub const TAG_BNODE: &[u8] = b"frccr.v2.bnode\0";
/// Spine node: `H(spine; cell, band, T_band, S_(band+1))`.
pub const TAG_SPINE: &[u8] = b"frccr.v2.spine\0";

/// Where an attempt sits in a banded cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// In band `b`, at index `k` of that band's complete tree.
    Band { b: u8, k: u32 },
    /// The last attempt, `2^n - 1`, which is the bottom of the spine.
    Tail,
}

/// Where attempt `j` sits in a cell of `2^n` attempts, or `None` if it is not one of them.
pub fn slot(j: u32, n: u8) -> Option<Slot> {
    if n == 0 || n > MAX_HEIGHT { return None; }
    let count = 1u64.checked_shl(u32::from(n))?;
    let j1 = u64::from(j).checked_add(1)?;
    if j1 > count { return None; }
    if j1 == count { return Some(Slot::Tail); }
    // floor(log2(j + 1)) < n <= MAX_HEIGHT, and k = j + 1 - 2^b < 2^b, so both conversions are exact
    let b = 63u32.checked_sub(j1.leading_zeros())?;
    let k = j1.checked_sub(1u64.checked_shl(b)?)?;
    Some(Slot::Band { b: u8::try_from(b).ok()?, k: u32::try_from(k).ok()? })
}

/// The exact path length a reveal of attempt `j` must carry: `2b + 1` in band `b`, `n` for the tail.
pub fn path_len(j: u32, n: u8) -> Option<usize> {
    match slot(j, n)? {
        Slot::Band { b, .. } => usize::from(b).checked_mul(2)?.checked_add(1),
        Slot::Tail => Some(usize::from(n)),
    }
}

fn bnode(cell: &[u8], b: u8, level: u8, index: u32, l: &Digest, r: &Digest) -> Digest {
    h(TAG_BNODE, &[cell, &[b], &[level], &index.to_le_bytes(), l, r])
}

fn spine(cell: &[u8], b: u8, t: &Digest, s: &Digest) -> Digest { h(TAG_SPINE, &[cell, &[b], t, s]) }

/// The root that `leaf` (attempt `j`'s leaf hash) and `path` prove, or `None` if the path's length is not exactly
/// `path_len(j, n)`. `cell` is the 45-byte cell prefix every node of the cell binds.
pub fn root_from_path(cell: &[u8], j: u32, leaf: &Digest, path: &[Digest], n: u8) -> Option<Digest> {
    let at = slot(j, n)?;
    if path.len() != path_len(j, n)? { return None; }
    let mut acc = *leaf;
    let (top, rest) = match at {
        Slot::Band { b, k } => {
            let (inside, after) = path.split_at_checked(usize::from(b))?;
            let mut idx = k;
            for (lvl, sib) in (0u8..).zip(inside) {
                let parent = idx >> 1;
                acc = if idx & 1 == 0 { bnode(cell, b, lvl, parent, &acc, sib) } else { bnode(cell, b, lvl, parent, sib, &acc) };
                idx = parent;
            }
            let (s_next, after) = after.split_first()?;
            acc = spine(cell, b, &acc, s_next);
            (b, after)
        }
        Slot::Tail => (n, path),
    };
    // Up the spine: S_c = spine(c, T_c, S_(c+1)) for c = top - 1 down to 0, one T per step. The length check above
    // makes `rest` exactly `top` long, so the zip consumes all of it.
    for (c, t) in (0..top).rev().zip(rest) {
        acc = spine(cell, c, t, &acc);
    }
    Some(acc)
}

/// A whole banded cell: each band's levels (level 0 = leaves) and the spine `S_0..=S_n`.
pub struct Tree {
    bands: Vec<Vec<Vec<Digest>>>,
    spine: Vec<Digest>,
}

impl Tree {
    /// Build a cell of `2^n` attempts from `leaf_at(j)`. The work is the flat tree's: one leaf per attempt and about
    /// as many inner nodes.
    pub fn build(cell: &[u8], n: u8, leaf_at: impl Fn(u32) -> Digest) -> Option<Tree> {
        slot(0, n)?; // the one place a height is judged valid
        let mut bands = Vec::with_capacity(usize::from(n));
        for b in 0..n {
            let size = 1u32.checked_shl(u32::from(b))?;
            let first = size.checked_sub(1)?;
            let leaves = (0..size).map(|k| first.checked_add(k).map(&leaf_at)).collect::<Option<Vec<_>>>()?;
            let mut levels = vec![leaves];
            for lvl in 0..b {
                let next = (0u32..).zip(levels.last()?.chunks_exact(2))
                    .map(|(i, p)| match p { [l, r] => Some(bnode(cell, b, lvl, i, l, r)), _ => None })
                    .collect::<Option<Vec<_>>>()?;
                levels.push(next);
            }
            bands.push(levels);
        }
        let tail = u32::try_from(1u64.checked_shl(u32::from(n))?.checked_sub(1)?).ok()?;
        let mut spine_nodes = vec![leaf_at(tail)]; // S_n
        for b in (0..n).rev() {
            let t = bands.get(usize::from(b))?.last()?.first()?;
            let s = spine(cell, b, t, spine_nodes.last()?);
            spine_nodes.push(s);
        }
        spine_nodes.reverse(); // index c is S_c
        Some(Tree { bands, spine: spine_nodes })
    }

    /// Visit every node, so a wallet can wipe the tree before dropping it.
    pub fn for_each_node_mut(&mut self, mut f: impl FnMut(&mut Digest)) {
        self.bands.iter_mut().flatten().flatten().for_each(&mut f);
        self.spine.iter_mut().for_each(f);
    }

    /// The cell root `S_0`.
    pub fn root(&self) -> Option<Digest> { self.spine.first().copied() }

    /// The path for attempt `j`, in the order `root_from_path` reads it.
    pub fn path(&self, j: u32) -> Option<Vec<Digest>> {
        let n = u8::try_from(self.bands.len()).ok()?;
        let mut out = Vec::with_capacity(path_len(j, n)?);
        let top = match slot(j, n)? {
            Slot::Band { b, k } => {
                let levels = self.bands.get(usize::from(b))?;
                let mut idx = usize::try_from(k).ok()?;
                for lvl in levels.iter().take(usize::from(b)) {
                    out.push(*lvl.get(idx ^ 1)?);
                    idx >>= 1;
                }
                out.push(*self.spine.get(usize::from(b).checked_add(1)?)?);
                b
            }
            Slot::Tail => n,
        };
        for c in (0..top).rev() {
            out.push(*self.bands.get(usize::from(c))?.last()?.first()?);
        }
        Some(out)
    }
}
