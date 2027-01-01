//! The reveal's finality rule, shared by both programs so they cannot drift (docs/QUANTUM-STRICT.md).
//!
//! A reveal passes witnesses; each program classifies them (it owns the account parsing that needs the runtime) and
//! asks `proven` whether the attempt's close is final. Three kinds:
//! - a vote account's `root_slot`, written by the runtime from verified (classical, BLS) finalization certificates;
//! - Afterglow's `Latest`, a Falcon-512 checkpoint of 60% of stake (post-quantum);
//! - the epoch-stakes table, the runtime's exact stake set for an epoch, which makes vote witnesses count by stake.

/// The epoch-stakes program (`Stakes3chUwJJn6hX3Ts5oBP9nJCjd6HRRLyFa1mzYH`), the same on devnet and mainnet.
pub const STAKES_PROGRAM: [u8; 32] = [6, 161, 216, 23, 229, 27, 144, 180, 227, 49, 48, 227, 150, 125, 7, 209, 214, 123, 145, 255, 139,
                                      133, 63, 38, 141, 159, 19, 167, 69, 5, 83, 26];
/// Its `current` table, PDA `["stake", "current"]` (`9rWmn3hLqDRk1o336UPsqCi7hsBys2mAdRcDtMPWDQVa`).
pub const STAKES_CURRENT: [u8; 32] = [131, 140, 158, 77, 230, 54, 186, 67, 49, 102, 0, 13, 51, 167, 25, 160, 245, 207, 188, 222, 162,
                                      165, 121, 62, 237, 175, 246, 78, 44, 115, 163, 165];

/// A witness as the program classified it.
pub enum Witness<'a> {
    /// A vote account: its address and `root_slot` (None if it has none or does not parse).
    Vote { key: &'a [u8; 32], root: Option<u64> },
    /// Afterglow's `Latest`: the slot it proves (None if empty or malformed).
    Checkpoint(Option<u64>),
    /// The epoch-stakes `current` table, raw bytes.
    Stakes(&'a [u8]),
}

/// The epoch-stakes table (little-endian, no discriminator): epoch u64 at 0, total u64 at 8, count u16 at 16, stakes
/// `[u64; n]` at 24 (descending), addresses `[[u8; 32]; n]` after them, in the same order.
pub struct Stakes<'a> { pub epoch: u64, pub total: u64, n: usize, d: &'a [u8] }

impl<'a> Stakes<'a> {
    pub fn parse(d: &'a [u8]) -> Option<Self> {
        let epoch = u64::from_le_bytes(d.get(0..8)?.try_into().ok()?);
        let total = u64::from_le_bytes(d.get(8..16)?.try_into().ok()?);
        let n = u16::from_le_bytes(d.get(16..18)?.try_into().ok()?) as usize;
        d.get(24..24 + 40 * n)?;
        (n > 0 && total > 0).then_some(Stakes { epoch, total, n, d })
    }
    /// The listed vote accounts with their stakes, largest first (the table's own order).
    pub fn largest(&self) -> impl Iterator<Item = ([u8; 32], u64)> + '_ {
        let a0 = 24 + 8 * self.n;
        (0..self.n).filter_map(move |k| {
            let key: [u8; 32] = self.d.get(a0 + 32 * k..a0 + 32 * k + 32)?.try_into().ok()?;
            let stake = u64::from_le_bytes(self.d.get(24 + 8 * k..32 + 8 * k)?.try_into().ok()?);
            Some((key, stake))
        })
    }

    /// The stake of `vote` in this table, or 0 if it is not listed. The table is sorted by stake, so the large
    /// validators a wallet passes are found first.
    pub fn stake_of(&self, vote: &[u8; 32]) -> u64 {
        let a0 = 24 + 8 * self.n;
        for k in 0..self.n {
            if self.d.get(a0 + 32 * k..a0 + 32 * k + 32) == Some(&vote[..]) {
                return self.d.get(24 + 8 * k..32 + 8 * k).and_then(|b| b.try_into().ok()).map_or(0, u64::from_le_bytes);
            }
        }
        0
    }
}

/// Whether the witnesses prove slot `close` final in `epoch`.
///
/// - A checkpoint at or past the close proves it, always.
/// - `strict` (the account's `SHAPE_STRICT` bit): nothing else does.
/// - Otherwise vote witnesses with a root at or past the close prove it. If a stakes table for this epoch is passed,
///   they count only as listed there, each address once, and together must hold at least a third of the epoch's stake.
///   A table for another epoch, or one that does not parse, proves nothing and stops vote witnesses counting.
pub fn proven(close: u64, epoch: u64, strict: bool, ws: &[Witness]) -> bool {
    if ws.iter().any(|w| matches!(w, Witness::Checkpoint(Some(s)) if *s >= close)) { return true; }
    if strict { return false; }
    let table = ws.iter().find_map(|w| if let Witness::Stakes(d) = w { Some(*d) } else { None });
    let final_votes = || ws.iter().filter_map(|w| match w { Witness::Vote { key, root: Some(r) } if *r >= close => Some(*key), _ => None });
    match table {
        None => final_votes().next().is_some(),
        Some(d) => {
            let Some(t) = Stakes::parse(d).filter(|t| t.epoch == epoch) else { return false };
            let mut seen: [Option<&[u8; 32]>; 64] = [None; 64];
            let mut sum: u128 = 0;
            for (k, key) in final_votes().take(64).enumerate() {
                if seen[..k].contains(&Some(key)) { continue; }
                seen[k] = Some(key);
                sum += t.stake_of(key) as u128;
            }
            sum * 3 >= t.total as u128
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table(epoch: u64, rows: &[([u8; 32], u64)]) -> Vec<u8> {
        let total: u64 = rows.iter().map(|r| r.1).sum();
        let mut d = Vec::new();
        d.extend_from_slice(&epoch.to_le_bytes());
        d.extend_from_slice(&total.to_le_bytes());
        d.extend_from_slice(&(rows.len() as u16).to_le_bytes());
        d.extend_from_slice(&[0; 6]);
        for r in rows { d.extend_from_slice(&r.1.to_le_bytes()); }
        for r in rows { d.extend_from_slice(&r.0); }
        d
    }
    const A: [u8; 32] = [1; 32];
    const B: [u8; 32] = [2; 32];
    const C: [u8; 32] = [3; 32];
    const Z: [u8; 32] = [9; 32]; // a vote account with no stake

    #[test]
    fn a_checkpoint_past_the_close_proves_it_even_when_strict() {
        assert!(proven(100, 5, true, &[Witness::Checkpoint(Some(100))]));
        assert!(!proven(100, 5, true, &[Witness::Checkpoint(Some(99))]));
        assert!(!proven(100, 5, true, &[Witness::Checkpoint(None)]));
    }

    #[test]
    fn strict_ignores_votes_and_tables() {
        let t = table(5, &[(A, 90), (B, 10)]);
        assert!(!proven(100, 5, true, &[Witness::Vote { key: &A, root: Some(200) }, Witness::Stakes(&t)]));
    }

    #[test]
    fn without_a_table_any_final_vote_witness_counts_as_before() {
        assert!(proven(100, 5, false, &[Witness::Vote { key: &Z, root: Some(100) }]));
        assert!(!proven(100, 5, false, &[Witness::Vote { key: &Z, root: Some(99) }]));
        assert!(!proven(100, 5, false, &[]));
    }

    #[test]
    fn with_a_table_votes_count_by_stake() {
        let t = table(5, &[(A, 50), (B, 30), (C, 20)]);
        // an unstaked vote account proves nothing once the table is passed
        assert!(!proven(100, 5, false, &[Witness::Stakes(&t), Witness::Vote { key: &Z, root: Some(500) }]));
        // 20 of 100 is under a third; 20 + 30 is over it
        assert!(!proven(100, 5, false, &[Witness::Stakes(&t), Witness::Vote { key: &C, root: Some(100) }]));
        assert!(proven(100, 5, false, &[Witness::Stakes(&t), Witness::Vote { key: &C, root: Some(100) }, Witness::Vote { key: &B, root: Some(101) }]));
        // a witness whose root is before the close adds nothing
        assert!(!proven(100, 5, false, &[Witness::Stakes(&t), Witness::Vote { key: &C, root: Some(100) }, Witness::Vote { key: &B, root: Some(99) }]));
        // the same address twice counts once
        assert!(!proven(100, 5, false, &[Witness::Stakes(&t), Witness::Vote { key: &C, root: Some(100) }, Witness::Vote { key: &C, root: Some(100) }]));
        // a table for another epoch, or a damaged one, stops votes counting
        let old = table(4, &[(A, 50), (B, 30), (C, 20)]);
        assert!(!proven(100, 5, false, &[Witness::Stakes(&old), Witness::Vote { key: &A, root: Some(100) }]));
        assert!(!proven(100, 5, false, &[Witness::Stakes(&t[..30]), Witness::Vote { key: &A, root: Some(100) }]));
        assert!(!proven(100, 5, false, &[Witness::Stakes(&table(5, &[])), Witness::Vote { key: &A, root: Some(100) }]));
    }

    #[test]
    fn stake_of_reads_the_matching_row() {
        let d = table(5, &[(A, 50), (B, 30)]);
        let t = Stakes::parse(&d).unwrap();
        assert_eq!((t.epoch, t.total, t.stake_of(&B), t.stake_of(&Z)), (5, 80, 30, 0));
        assert_eq!(t.largest().collect::<Vec<_>>(), vec![(A, 50), (B, 30)]);
    }
}
