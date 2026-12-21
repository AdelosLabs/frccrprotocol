//! The part of Solana an FR-CCR host needs, written out instead of taken from the SDK: addresses, program-derived
//! addresses, legacy messages and their signatures.
//!
//! Wire format: Solana documentation, "Transactions" (legacy message: header, account keys, recent blockhash,
//! instructions; compact-u16 lengths). `tests/wire.rs` checks every byte against @solana/kit.

use ed25519_dalek::{Signer, SigningKey, VerifyingKey};
use sha2::{Digest, Sha256};

pub type Pubkey = [u8; 32];

/// The system program's address is 32 zero bytes ("11111111111111111111111111111111" in base58).
pub const SYSTEM: Pubkey = [0; 32];

/// A legacy transaction may be at most 1232 bytes: the IPv6 minimum MTU of 1280 less 48 bytes of headers.
pub const PACKET_DATA_SIZE: usize = 1232;

/// A version 1 transaction (SIMD-0385) may be at most 4096 bytes.
pub const V1_SIZE: usize = 4096;

pub fn b58(p: &[u8]) -> String { bs58::encode(p).into_string() }

/// Parse, don't validate: a base58 string that is not exactly 32 bytes is not an address.
pub fn pubkey(s: &str) -> Result<Pubkey, String> {
    let v = bs58::decode(s).into_vec().map_err(|_| "not a base58 address".to_string())?;
    Pubkey::try_from(v).map_err(|_| "not a 32-byte address".to_string())
}

/// A program-derived address must not be a point on the ed25519 curve, so that no private key can sign for it.
fn on_curve(p: &Pubkey) -> bool { VerifyingKey::from_bytes(p).is_ok() }

/// `find_program_address`: sha256(seeds || bump || program || "ProgramDerivedAddress") for bump = 255 down to 0, the
/// first result off the curve. About half of all hashes are off the curve, so the loop ends within a few tries.
pub fn find_pda(seeds: &[&[u8]], program: &Pubkey) -> Option<(Pubkey, u8)> {
    (0..=255u8).rev().find_map(|bump| {
        let mut h = Sha256::new();
        for s in seeds { h.update(s); }
        h.update([bump]);
        h.update(program);
        h.update(b"ProgramDerivedAddress");
        let a: Pubkey = h.finalize().into();
        (!on_curve(&a)).then_some((a, bump))
    })
}

/// Anchor's instruction discriminator: sha256("global:" || name)[0..8].
pub fn disc(name: &str) -> [u8; 8] {
    let d: [u8; 32] = Sha256::digest(format!("global:{name}").as_bytes()).into();
    let (head, _) = d.split_first_chunk::<8>().expect("invariant: a sha256 digest has 32 bytes");
    *head
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Meta { pub key: Pubkey, pub signer: bool, pub writable: bool }

impl Meta {
    pub fn w(key: Pubkey) -> Self { Meta { key, signer: false, writable: true } }
    pub fn r(key: Pubkey) -> Self { Meta { key, signer: false, writable: false } }
    pub fn ws(key: Pubkey) -> Self { Meta { key, signer: true, writable: true } }
}

#[derive(Clone, Debug)]
pub struct Ix { pub program: Pubkey, pub accounts: Vec<Meta>, pub data: Vec<u8> }

/// compact-u16: seven bits per byte, low bits first, the high bit set on every byte but the last.
fn compact(len: usize, b: &mut Vec<u8>) -> Result<(), String> {
    let mut v = u16::try_from(len).map_err(|_| "a length above 65535 has no compact-u16 form".to_string())?;
    loop {
        let low = (v & 0x7f) as u8; // masked to seven bits: the cast loses nothing
        v >>= 7;
        if v == 0 { b.push(low); return Ok(()); }
        b.push(low | 0x80);
    }
}

pub struct Message {
    pub bytes: Vec<u8>,
    /// The accounts that must sign, in order; the fee payer first.
    pub signers: Vec<Pubkey>,
}

/// The accounts of a message in order, with the header counts. The fee payer comes first, then writable signers,
/// read-only signers, writable accounts and read-only accounts. Each account appears once, with the strongest role
/// any instruction gives it, and programs are read-only accounts. Shared by the legacy and version 1 formats.
fn accounts(payer: &Pubkey, ixs: &[Ix]) -> Result<(Vec<Meta>, [u8; 3]), String> {
    let mut keys: Vec<Meta> = Vec::new();
    let mut add = |m: Meta| match keys.iter_mut().find(|k| k.key == m.key) {
        Some(k) => { k.signer |= m.signer; k.writable |= m.writable; }
        None => keys.push(m),
    };
    for ix in ixs {
        for a in &ix.accounts { add(a.clone()); }
        add(Meta::r(ix.program));
    }
    keys.retain(|k| &k.key != payer);
    let class = |m: &Meta| match (m.signer, m.writable) { (true, true) => 0, (true, false) => 1, (false, true) => 2, _ => 3 };
    keys.sort_by_key(class); // a stable sort: within a class, accounts keep the order they first appeared in
    keys.insert(0, Meta::ws(*payer));
    // a program that is also written to, or that signs, cannot execute: the runtime refuses such a transaction
    if ixs.iter().any(|ix| keys.iter().any(|k| k.key == ix.program && (k.writable || k.signer))) {
        return Err("a program account is writable or a signer".into());
    }
    let count = |f: fn(&Meta) -> bool| u8::try_from(keys.iter().filter(|k| f(k)).count());
    let too_many = |_| "more than 255 accounts in one message".to_string();
    let header = [count(|k| k.signer).map_err(too_many)?, count(|k| k.signer && !k.writable).map_err(too_many)?,
                  count(|k| !k.signer && !k.writable).map_err(too_many)?];
    Ok((keys, header))
}

fn index_of(keys: &[Meta], key: &Pubkey) -> Result<u8, String> {
    let p = keys.iter().position(|m| &m.key == key).ok_or("invariant: every account was added by accounts()")?;
    u8::try_from(p).map_err(|_| "more than 255 accounts in one message".into())
}

/// A legacy message: header, compact-u16 account list, blockhash, compact-u16 instruction list.
pub fn message(payer: &Pubkey, ixs: &[Ix], blockhash: &[u8; 32]) -> Result<Message, String> {
    let (keys, header) = accounts(payer, ixs)?;
    let mut b = header.to_vec();
    compact(keys.len(), &mut b)?;
    for k in &keys { b.extend_from_slice(&k.key); }
    b.extend_from_slice(blockhash);
    compact(ixs.len(), &mut b)?;
    for ix in ixs {
        b.push(index_of(&keys, &ix.program)?);
        compact(ix.accounts.len(), &mut b)?;
        for a in &ix.accounts { b.push(index_of(&keys, &a.key)?); }
        compact(ix.data.len(), &mut b)?;
        b.extend_from_slice(&ix.data);
    }
    Ok(Message { bytes: b, signers: keys.iter().filter(|k| k.signer).map(|k| k.key).collect() })
}

/// The compute and data budget of a version 1 transaction, carried in the message instead of compute budget
/// instructions. A version 1 transaction gets zero compute and zero loaded data unless they are set here.
#[derive(Clone, Copy, Debug, Default)]
pub struct Budget { pub priority_fee_lamports: Option<u64>, pub compute_units: Option<u32>, pub loaded_data: Option<u32>, pub heap: Option<u32> }

/// SIMD-0385 config mask bits: the priority fee takes bits 0 and 1 together (a u64 value), the rest one bit each.
const MASK_PRIORITY_FEE: u32 = 0b11;
const MASK_COMPUTE_UNITS: u32 = 0b100;
const MASK_LOADED_DATA: u32 = 0b1000;
const MASK_HEAP: u32 = 0b1_0000;
/// The version byte: the high bit (0x80) marks a versioned message, the low seven bits are the version (1).
const VERSION_1: u8 = 0x81;

/// A version 1 message (SIMD-0385): version byte, header, config mask, blockhash, instruction and account counts,
/// accounts, config values (fee u64, then compute, loaded data, heap as u32, each only if its bit is set), one fixed
/// header per instruction (program index u8, account count u8, data length u16), then each instruction's account
/// indices and data. Fixed-width counts: no compact-u16 anywhere.
pub fn message_v1(payer: &Pubkey, ixs: &[Ix], blockhash: &[u8; 32], budget: &Budget) -> Result<Message, String> {
    let (keys, header) = accounts(payer, ixs)?;
    let n_ix = u8::try_from(ixs.len()).map_err(|_| "more than 255 instructions")?;
    let n_keys = u8::try_from(keys.len()).map_err(|_| "more than 255 accounts in one message")?;
    let mask = budget.priority_fee_lamports.map_or(0, |_| MASK_PRIORITY_FEE) | budget.compute_units.map_or(0, |_| MASK_COMPUTE_UNITS)
        | budget.loaded_data.map_or(0, |_| MASK_LOADED_DATA) | budget.heap.map_or(0, |_| MASK_HEAP);
    let mut b = vec![VERSION_1];
    b.extend_from_slice(&header);
    b.extend_from_slice(&mask.to_le_bytes());
    b.extend_from_slice(blockhash);
    b.push(n_ix);
    b.push(n_keys);
    for k in &keys { b.extend_from_slice(&k.key); }
    if let Some(v) = budget.priority_fee_lamports { b.extend_from_slice(&v.to_le_bytes()); }
    for v in [budget.compute_units, budget.loaded_data, budget.heap].into_iter().flatten() { b.extend_from_slice(&v.to_le_bytes()); }
    for ix in ixs {
        b.push(index_of(&keys, &ix.program)?);
        b.push(u8::try_from(ix.accounts.len()).map_err(|_| "more than 255 accounts in one instruction")?);
        b.extend_from_slice(&u16::try_from(ix.data.len()).map_err(|_| "instruction data above 65535 bytes")?.to_le_bytes());
    }
    for ix in ixs {
        for a in &ix.accounts { b.push(index_of(&keys, &a.key)?); }
        b.extend_from_slice(&ix.data);
    }
    Ok(Message { bytes: b, signers: keys.iter().filter(|k| k.signer).map(|k| k.key).collect() })
}

/// A signed version 1 transaction: the message first, then one signature per signer with no count (the header
/// gives it).
pub fn transaction_v1(signers: &[&SigningKey], ixs: &[Ix], blockhash: &[u8; 32], budget: &Budget) -> Result<(Vec<u8>, [u8; 64]), String> {
    let payer = signers.first().ok_or("no fee payer")?.verifying_key().to_bytes();
    let m = message_v1(&payer, ixs, blockhash, budget)?;
    let sigs = sign_all(&m, signers)?;
    let mut tx = m.bytes.clone();
    for s in &sigs { tx.extend_from_slice(s); }
    if tx.len() > V1_SIZE { return Err(format!("transaction is {} bytes, above the {V1_SIZE}-byte limit", tx.len())); }
    let first = *sigs.first().ok_or("invariant: the fee payer always signs")?;
    Ok((tx, first))
}

fn sign_all(m: &Message, signers: &[&SigningKey]) -> Result<Vec<[u8; 64]>, String> {
    m.signers.iter().map(|want| {
        signers.iter().find(|s| &s.verifying_key().to_bytes() == want)
            .map(|s| s.sign(&m.bytes).to_bytes())
            .ok_or_else(|| format!("no signer for {}", b58(want)))
    }).collect()
}

/// A signed transaction and its first signature (the transaction id). `signers` holds the fee payer first and every
/// other key the message needs; a missing signer is an error, never a transaction sent short of a signature.
pub fn transaction(signers: &[&SigningKey], ixs: &[Ix], blockhash: &[u8; 32]) -> Result<(Vec<u8>, [u8; 64]), String> {
    let payer = signers.first().ok_or("no fee payer")?.verifying_key().to_bytes();
    let m = message(&payer, ixs, blockhash)?;
    let sigs = sign_all(&m, signers)?;
    let mut tx = Vec::with_capacity(1 + 64 * sigs.len() + m.bytes.len());
    compact(sigs.len(), &mut tx)?;
    for s in &sigs { tx.extend_from_slice(s); }
    tx.extend_from_slice(&m.bytes);
    if tx.len() > PACKET_DATA_SIZE { return Err(format!("transaction is {} bytes, above the {PACKET_DATA_SIZE}-byte limit", tx.len())); }
    let first = *sigs.first().ok_or("invariant: the fee payer always signs")?;
    Ok((tx, first))
}

/// The fee payer from a Solana keypair file: a JSON array of 64 bytes, the secret seed then the public key.
pub fn keypair_file(path: &str) -> Result<SigningKey, String> {
    // the error names the failure, never the file's content
    let t = std::fs::read_to_string(path).map_err(|e| format!("keypair file: {}", e.kind()))?;
    let v: Vec<u8> = serde_json::from_str(&t).map_err(|_| "keypair file: not a JSON byte array".to_string())?;
    let pair: &[u8; 64] = v.as_slice().try_into().map_err(|_| "keypair file: not 64 bytes".to_string())?;
    let (seed, public) = pair.split_first_chunk::<32>().expect("invariant: 64 = 32 + 32");
    let sk = SigningKey::from_bytes(seed);
    if sk.verifying_key().as_bytes()[..] != public[..] { return Err("keypair file: the public half does not match".into()); }
    Ok(sk)
}

/// Bytes from the operating system's random source. A host without one cannot run a wallet, so failing is the only
/// safe answer: a predictable request id or filler digest is worse than no transaction.
pub fn random<const K: usize>() -> [u8; K] {
    let mut b = [0u8; K];
    getrandom::getrandom(&mut b).expect("the operating system's random source failed");
    b
}
