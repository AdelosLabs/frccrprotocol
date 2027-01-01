//! Afterglow's post-quantum finality checkpoint (blueshift-gg/afterglow), read without trusting its sender.
//!
//! Validators holding at least 60% of the epoch's stake sign `(genesis, slot, bank hash)` with Falcon-512 every 64
//! slots, and the Afterglow program moves one account, `Latest`, forward when a checkpoint reaches that quorum. The
//! program checks the signatures and that `(slot, bank hash)` is in the cluster's own SlotHashes, so a `Latest` read in
//! the same snapshot as the vault proves that snapshot's history up to `slot` under a quorum that BLS forgery cannot
//! make (docs/QUANTUM-STRICT.md).
//!
//! Layout, from `crates/afterglow/src/lib.rs` upstream: an 8-byte discriminator, the slot (u64 LE) at 8, the quorum
//! address at 16, the message hash at 48, the bump at 80, and the 94-byte message at 81: a 22-byte header, the genesis
//! hash, the slot again, the bank hash. Anything else proves nothing.

/// The Afterglow program (`Afterg1owgMvi2UpoXsuQUsFYPEXR7MXJQfv3T5B1xGQ`), the same on every cluster.
pub const PROGRAM: [u8; 32] = [143, 175, 168, 47, 92, 218, 0, 21, 3, 7, 13, 192, 136, 152, 53, 121, 55, 106, 40, 210, 187, 84,
                               170, 228, 41, 175, 17, 55, 7, 176, 91, 217];
/// Its `Latest` PDA, seed `latest` (`4CMuo1Av846ucgabiWVtL7Kyub6SGjhfXNz1RoZyfXMk`).
pub const LATEST: [u8; 32] = [47, 124, 23, 203, 107, 158, 121, 237, 77, 133, 90, 52, 155, 51, 237, 198, 241, 89, 67, 188, 237, 25,
                              247, 43, 143, 74, 110, 52, 252, 244, 201, 219];
pub const DISC: [u8; 8] = [0xee, 0x54, 0x39, 0x5b, 0xde, 0x0a, 0xe5, 0xa7];
pub const HEADER: [u8; 22] = *b"afterglow-attestation\x02";
pub const SLOT: usize = 8;
pub const MESSAGE: usize = 81;
pub const MESSAGE_LEN: usize = 94;
pub const LEN: usize = MESSAGE + MESSAGE_LEN;
const M_GENESIS: usize = MESSAGE + 22;
const M_SLOT: usize = M_GENESIS + 32;
pub const BANK_HASH: usize = M_SLOT + 8;

/// The slot `Latest` proves post-quantum final on the cluster with this genesis hash, or None.
///
/// The caller passes the account's key and owner as the provider returned them; both must be Afterglow's. An empty
/// `Latest` (slot 0, before the first quorum), a wrong header or genesis, or a message whose slot differs from the
/// account's own, proves nothing.
pub fn latest_slot(key: &[u8; 32], owner: &[u8; 32], data: &[u8], genesis: &[u8; 32]) -> Option<u64> {
    if key != &LATEST || owner != &PROGRAM || data.len() != LEN || data[..8] != DISC { return None; }
    if data[MESSAGE..M_GENESIS] != HEADER || &data[M_GENESIS..M_SLOT] != genesis { return None; }
    let slot = u64::from_le_bytes(data[SLOT..SLOT + 8].try_into().ok()?);
    if slot == 0 || u64::from_le_bytes(data[M_SLOT..M_SLOT + 8].try_into().ok()?) != slot { return None; }
    Some(slot)
}

/// `latest_slot` for a program reading the account on its own cluster: everything but the genesis hash is checked.
/// Afterglow accepts a checkpoint only for a `(slot, bank hash)` in this cluster's SlotHashes, so an account that
/// passes here is this cluster's.
pub fn latest_slot_here(key: &[u8; 32], owner: &[u8; 32], data: &[u8]) -> Option<u64> {
    let g: [u8; 32] = data.get(M_GENESIS..M_SLOT)?.try_into().ok()?;
    latest_slot(key, owner, data, &g)
}

/// A well-formed `Latest` for tests and simulators.
pub fn encode_latest(slot: u64, genesis: &[u8; 32], bank_hash: &[u8; 32]) -> [u8; LEN] {
    let mut d = [0u8; LEN];
    d[..8].copy_from_slice(&DISC);
    d[SLOT..SLOT + 8].copy_from_slice(&slot.to_le_bytes());
    d[80] = 255;
    d[MESSAGE..M_GENESIS].copy_from_slice(&HEADER);
    d[M_GENESIS..M_SLOT].copy_from_slice(genesis);
    d[M_SLOT..M_SLOT + 8].copy_from_slice(&slot.to_le_bytes());
    d[BANK_HASH..BANK_HASH + 32].copy_from_slice(bank_hash);
    d
}

#[cfg(test)]
mod tests {
    use super::*;
    const G: [u8; 32] = [3; 32];

    #[test]
    fn a_well_formed_latest_proves_its_slot() {
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &encode_latest(1_000, &G, &[9; 32]), &G), Some(1_000));
    }

    #[test]
    fn anything_else_proves_nothing() {
        let good = encode_latest(1_000, &G, &[9; 32]);
        assert_eq!(latest_slot(&[1; 32], &PROGRAM, &good, &G), None, "another account");
        assert_eq!(latest_slot(&LATEST, &[1; 32], &good, &G), None, "another owner");
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &good, &[4; 32]), None, "another cluster");
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &good[..LEN - 1], &G), None, "truncated");
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &encode_latest(0, &G, &[9; 32]), &G), None, "empty, before any quorum");
        let mut d = good; d[0] ^= 1;
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &d, &G), None, "discriminator");
        let mut d = good; d[MESSAGE + 21] = 3;
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &d, &G), None, "message version");
        let mut d = good; d[M_SLOT] ^= 1;
        assert_eq!(latest_slot(&LATEST, &PROGRAM, &d, &G), None, "message slot differs from the account's");
    }

    #[test]
    fn on_chain_reading_skips_only_the_genesis() {
        let good = encode_latest(1_000, &G, &[9; 32]);
        assert_eq!(latest_slot_here(&LATEST, &PROGRAM, &good), Some(1_000));
        assert_eq!(latest_slot_here(&LATEST, &[1; 32], &good), None);
        assert_eq!(latest_slot_here(&LATEST, &PROGRAM, &encode_latest(0, &G, &[9; 32])), None);
        assert_eq!(latest_slot_here(&LATEST, &PROGRAM, &good[..100]), None);
    }

    #[test]
    fn the_upstream_layout_constants_add_up() {
        assert_eq!(LEN, 175);
        assert_eq!(BANK_HASH + 32, LEN);
    }
}
