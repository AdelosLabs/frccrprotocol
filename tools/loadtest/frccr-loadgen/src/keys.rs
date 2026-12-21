//! Every key in a load test comes from one 32-byte master seed and an index, so 100,000 accounts need no key files
//! and a run can be rebuilt from the seed alone. These are throwaway keys for a private test cluster: they hold
//! genesis lamports that exist nowhere else and must never be used on a public network.

use ed25519_dalek::SigningKey;
use frccr_engine::sol::Pubkey;
use sha2::{Digest as _, Sha256, Sha512};
use std::io::Read as _;

pub struct Master([u8; 32]);

/// Read the seed file: exactly 32 bytes.
pub fn load(path: &str) -> Result<Master, String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("{path}: {e}"))?;
    let mut b = [0u8; 32];
    f.read_exact(&mut b).map_err(|e| format!("{path}: {e}"))?;
    let mut extra = [0u8; 1];
    if f.read(&mut extra).map_err(|e| format!("{path}: {e}"))? != 0 { return Err(format!("{path}: longer than 32 bytes")); }
    Ok(Master(b))
}

/// Write a fresh seed from the operating system's generator. Refuses to overwrite.
pub fn create(path: &str) -> Result<(), String> {
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).map_err(|e| format!("/dev/urandom: {e}"))?;
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    { use std::os::unix::fs::OpenOptionsExt as _; opts.mode(0o600); }
    let mut f = opts.open(path).map_err(|e| format!("{path}: {e}"))?;
    std::io::Write::write_all(&mut f, &b).map_err(|e| format!("{path}: {e}"))
}

fn h256(m: &Master, tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(tag);
    h.update(m.0);
    for p in parts { h.update(p); }
    h.finalize().into()
}

/// Fee payer of account `i`.
pub fn payer(m: &Master, i: u32) -> SigningKey { SigningKey::from_bytes(&h256(m, b"frccr.loadtest.payer\0", &[&i.to_le_bytes()])) }

/// Relayer `r`, for packed runs: pays for many accounts' commits in one transaction.
pub fn relayer(m: &Master, r: u32) -> SigningKey { SigningKey::from_bytes(&h256(m, b"frccr.loadtest.relayer\0", &[&r.to_le_bytes()])) }

/// The FR-CCR key of account `i` on `track` (0 main, 1 recovery).
pub fn owner(m: &Master, i: u32, track: u8) -> frccr_core::Key {
    let mut h = Sha512::new();
    h.update(b"frccr.loadtest.owner\0");
    h.update(m.0);
    h.update(i.to_le_bytes());
    h.update([track]);
    h.finalize().into()
}

/// Recipient `k` of payment `p` of account `i`: a fresh address each time, so no two payments write the same
/// account and the scheduler sees no lock contention a real population of payees would not have.
pub fn recipient(m: &Master, i: u32, p: u8, k: u8) -> Pubkey { h256(m, b"frccr.loadtest.to\0", &[&i.to_le_bytes(), &[p, k]]) }
