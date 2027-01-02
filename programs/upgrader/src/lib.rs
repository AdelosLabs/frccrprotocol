//! FR-CCR upgrader: holds a program's upgrade authority and upgrades it in two transactions.
//!
//! Why it exists. An FR-CCR account cannot upgrade the FR-CCR program inside its own reveal: the reveal invokes the
//! program, and the loader's `Upgrade` takes the program being replaced as a writable account, which Solana refuses
//! for an address the same transaction invokes. Here the owner's approval and the upgrade are separate transactions.
//! The approval (a reveal that calls `Approve`) never names the program account; the execution (`Execute`, sent by
//! anyone) never invokes FR-CCR.
//!
//! One record per (program, owner), at the PDA ["upgrader", program, owner]. The record's own address is the upgrade
//! authority. A record made by anyone else for the same program has another address, so the loader refuses every
//! upgrade it signs: nothing here has to stop strangers from making records.
//!
//! What the owner approves is a buffer and the SHA-256 of its executable with trailing zeros removed: the hash
//! `solana-verify get-buffer-hash` and `get-executable-hash` print, so the owner checks a build and approves that
//! hash. `Approve` requires the buffer's authority to already be the record, so no one else can write to it; `Execute`
//! hashes the buffer again anyway, so the approval binds the bytes and not only an address.
//!
//! Instructions (first data byte):
//!   0 Create   payer (s,w), record (w), System.  data: program [32], owner [32], lamports u64 LE (rent)
//!   1 Approve  owner (s), record (w), buffer.  data: hash [32], spill [32] (receives the buffer's lamports)
//!   2 Execute  record (w), program data (w), program (w), buffer (w), spill (w), Rent, Clock, loader.  data: none
//!   3 Cancel   owner (s), record (w).  data: none
//!   4 Handover owner (s), record (w), target (w), new authority, loader.  data: none. Moves the authority of the
//!              program's data account, or of a buffer the record holds, to another key (for instance back to the
//!              owner); also clears any approval.
//!   5 ApproveMeta  owner (s), record (w), metadata, buffer.  data: hash [32]
//!   6 ExecuteMeta  record (w), metadata (w), buffer (w), program, program data, metadata program.
//!                  data: encoding, compression, format, data source (one byte each)
//! Record: "FRCCRUPG" || program [32] || owner [32] || bump || approved u8 || buffer [32] || hash [32] || spill [32].
//!
//! Metadata (the IDL explorers read). The program-metadata program lets the upgrade authority of a program rewrite its
//! canonical metadata, and the record is that authority, so the record can sign the write itself and no ordinary key
//! ever has to hold the program to publish an IDL. Anyone stages the bytes in a program-metadata buffer; the owner
//! approves SHA-256(encoding || compression || format || data source || the buffer's data) for one canonical metadata
//! account of the record's program (approved = 2; the metadata account's address sits where an upgrade keeps its
//! spill). `ExecuteMeta` hashes the buffer again, so bytes changed after the approval are refused, and an approval of
//! one kind can never be spent as the other.

use solana_account_info::AccountInfo;
use solana_instruction::{AccountMeta, Instruction};
use solana_program_error::{ProgramError, ProgramResult};
use solana_pubkey::Pubkey;

solana_program_entrypoint::entrypoint!(process);

pub const LOADER: Pubkey = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
pub const SYSTEM: Pubkey = Pubkey::from_str_const("11111111111111111111111111111111");
pub const RENT: Pubkey = Pubkey::from_str_const("SysvarRent111111111111111111111111111111111");
pub const CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
pub const MAGIC: &[u8; 8] = b"FRCCRUPG";
pub const RECORD_LEN: usize = 170;
const PROGRAM: core::ops::Range<usize> = 8..40;
const OWNER: core::ops::Range<usize> = 40..72;
const BUMP: usize = 72;
const APPROVED: usize = 73;
const BUFFER: core::ops::Range<usize> = 74..106;
const HASH: core::ops::Range<usize> = 106..138;
const SPILL: core::ops::Range<usize> = 138..170;
/// A loader buffer: u32 tag 1 (Buffer), Option tag, authority [32], then the executable.
const BUFFER_HEADER: usize = 37;
pub const METADATA_PROGRAM: Pubkey = Pubkey::from_str_const("ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S");
/// program-metadata accounts (Metadata and Buffer) start with a 96-byte header; a buffer's data follows it.
const META_HEADER: usize = 96;
const APPROVED_UPGRADE: u8 = 1;
const APPROVED_META: u8 = 2;

#[derive(Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Err { BadData = 1, NotSigner, BadRecord, NotOwner, BufferNotHeld, NotApproved, WrongBuffer, WrongSpill, WrongProgram, HashMismatch, BadSysvar, AlreadyExists, BadMetadata, WrongMetadata }
impl From<Err> for ProgramError { fn from(e: Err) -> Self { ProgramError::Custom(e as u32) } }

fn process(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    match data.first() {
        Some(0) => create(program_id, accounts, &data[1..]),
        Some(1) => approve(program_id, accounts, &data[1..]),
        Some(2) if data.len() == 1 => execute(program_id, accounts),
        Some(3) if data.len() == 1 => cancel(program_id, accounts),
        Some(4) if data.len() == 1 => handover(program_id, accounts),
        Some(5) => approve_meta(program_id, accounts, &data[1..]),
        Some(6) => execute_meta(program_id, accounts, &data[1..]),
        _ => Err(Err::BadData.into()),
    }
}

/// The record's contents, after checking it is ours and sits at its own PDA.
fn read(program_id: &Pubkey, record: &AccountInfo) -> Result<[u8; RECORD_LEN], ProgramError> {
    if record.owner != program_id || !record.is_writable { return Err(Err::BadRecord.into()); }
    let d = record.try_borrow_data()?;
    if d.len() != RECORD_LEN || &d[..8] != MAGIC { return Err(Err::BadRecord.into()); }
    let r: [u8; RECORD_LEN] = d[..].try_into().unwrap();
    let pda = Pubkey::create_program_address(&[b"upgrader", &r[PROGRAM], &r[OWNER], &[r[BUMP]]], program_id)
        .map_err(|_| Err::BadRecord)?;
    if pda != *record.key { return Err(Err::BadRecord.into()); }
    Ok(r)
}

fn owner_signed(r: &[u8; RECORD_LEN], owner: &AccountInfo) -> ProgramResult {
    if !owner.is_signer { return Err(Err::NotSigner.into()); }
    if owner.key.as_ref() != &r[OWNER] { return Err(Err::NotOwner.into()); }
    Ok(())
}

fn create(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() != 32 + 32 + 8 { return Err(Err::BadData.into()); }
    let [payer, record, system, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    if !payer.is_signer { return Err(Err::NotSigner.into()); }
    if *system.key != SYSTEM { return Err(Err::BadSysvar.into()); }
    let (program, owner) = (&data[..32], &data[32..64]);
    let lamports = u64::from_le_bytes(data[64..72].try_into().unwrap());
    let (pda, bump) = Pubkey::find_program_address(&[b"upgrader", program, owner], program_id);
    if *record.key != pda { return Err(Err::BadRecord.into()); }
    // lamports alone do not count: anyone can send them to this address (create_pda takes it over)
    if !record.data_is_empty() || *record.owner != SYSTEM { return Err(Err::AlreadyExists.into()); }
    create_pda(payer, record, system, lamports, RECORD_LEN as u64, program_id, &[b"upgrader", program, owner, &[bump]])?;
    // an account left with no lamports is wiped when the transaction ends: the call would succeed and save nothing
    if record.lamports() == 0 { return Err(Err::BadData.into()); }
    let mut d = record.try_borrow_mut_data()?;
    d[..8].copy_from_slice(MAGIC);
    d[PROGRAM].copy_from_slice(program);
    d[OWNER].copy_from_slice(owner);
    d[BUMP] = bump;
    Ok(())
}

fn approve(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() != 64 { return Err(Err::BadData.into()); }
    let [owner, record, buffer, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let r = read(program_id, record)?;
    owner_signed(&r, owner)?;
    {
        // the record must already hold the buffer, so its bytes can no longer change
        let b = buffer.try_borrow_data()?;
        if *buffer.owner != LOADER || b.len() < BUFFER_HEADER || b[..5] != [1, 0, 0, 0, 1] || b[5..37] != *record.key.as_ref() {
            return Err(Err::BufferNotHeld.into());
        }
    }
    let mut d = record.try_borrow_mut_data()?;
    d[APPROVED] = APPROVED_UPGRADE;
    d[BUFFER].copy_from_slice(buffer.key.as_ref());
    d[HASH].copy_from_slice(&data[..32]);
    d[SPILL].copy_from_slice(&data[32..64]);
    solana_msg::msg!("approved buffer {} for {}", buffer.key, Pubkey::new_from_array(r[PROGRAM].try_into().unwrap()));
    Ok(())
}

fn execute(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    let [record, program_data, program, buffer, spill, rent, clock, loader, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let r = read(program_id, record)?;
    if r[APPROVED] != APPROVED_UPGRADE { return Err(Err::NotApproved.into()); }
    if buffer.key.as_ref() != &r[BUFFER] { return Err(Err::WrongBuffer.into()); }
    if spill.key.as_ref() != &r[SPILL] { return Err(Err::WrongSpill.into()); }
    if program.key.as_ref() != &r[PROGRAM] { return Err(Err::WrongProgram.into()); }
    if *rent.key != RENT || *clock.key != CLOCK || *loader.key != LOADER { return Err(Err::BadSysvar.into()); }
    {
        let b = buffer.try_borrow_data()?;
        if b.len() < BUFFER_HEADER { return Err(Err::WrongBuffer.into()); }
        let exe = &b[BUFFER_HEADER..];
        let end = exe.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
        if solana_sha256_hasher::hash(&exe[..end]).to_bytes() != r[HASH] { return Err(Err::HashMismatch.into()); }
    }
    // the approval is used up before the loader runs; on any failure the whole transaction, this included, reverts
    record.try_borrow_mut_data()?[APPROVED..].fill(0);
    // UpgradeableLoaderInstruction::Upgrade; the loader checks the program data account and that the record is the
    // authority of both the program and the buffer
    let up = Instruction { program_id: LOADER, data: 3u32.to_le_bytes().to_vec(), accounts: vec![
        AccountMeta::new(*program_data.key, false), AccountMeta::new(*program.key, false), AccountMeta::new(*buffer.key, false),
        AccountMeta::new(*spill.key, false), AccountMeta::new_readonly(RENT, false), AccountMeta::new_readonly(CLOCK, false),
        AccountMeta::new_readonly(*record.key, true)] };
    solana_cpi::invoke_signed(&up, &[program_data.clone(), program.clone(), buffer.clone(), spill.clone(), rent.clone(), clock.clone(), record.clone(), loader.clone()],
        &[&[b"upgrader", &r[PROGRAM], &r[OWNER], &[r[BUMP]]]])?;
    solana_msg::msg!("upgraded {}", program.key);
    Ok(())
}

/// SHA-256 of the four format bytes and a program-metadata buffer's data: what the owner approves.
pub fn meta_hash(format: &[u8; 4], buffer_data: &[u8]) -> [u8; 32] {
    solana_sha256_hasher::hashv(&[format, buffer_data]).to_bytes()
}

fn approve_meta(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() != 32 { return Err(Err::BadData.into()); }
    let [owner, record, metadata, buffer, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let r = read(program_id, record)?;
    owner_signed(&r, owner)?;
    {
        // a canonical metadata account of the record's program: the only kind the record may write as upgrade authority
        let m = metadata.try_borrow_data()?;
        if *metadata.owner != METADATA_PROGRAM || m.len() < META_HEADER || m[0] != 2 || m[1..33] != r[PROGRAM] || m[66] != 1 {
            return Err(Err::BadMetadata.into());
        }
        let b = buffer.try_borrow_data()?;
        if *buffer.owner != METADATA_PROGRAM || b.len() < META_HEADER || b[0] != 1 { return Err(Err::WrongBuffer.into()); }
    }
    let mut d = record.try_borrow_mut_data()?;
    d[APPROVED] = APPROVED_META;
    d[BUFFER].copy_from_slice(buffer.key.as_ref());
    d[HASH].copy_from_slice(data);
    d[SPILL].copy_from_slice(metadata.key.as_ref());
    solana_msg::msg!("approved metadata buffer {} for {}", buffer.key, metadata.key);
    Ok(())
}

fn execute_meta(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let format: &[u8; 4] = data.try_into().map_err(|_| Err::BadData)?;
    let [record, metadata, buffer, program, program_data, meta_program, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let r = read(program_id, record)?;
    if r[APPROVED] != APPROVED_META { return Err(Err::NotApproved.into()); }
    if buffer.key.as_ref() != &r[BUFFER] { return Err(Err::WrongBuffer.into()); }
    if metadata.key.as_ref() != &r[SPILL] { return Err(Err::WrongMetadata.into()); }
    if program.key.as_ref() != &r[PROGRAM] { return Err(Err::WrongProgram.into()); }
    if *meta_program.key != METADATA_PROGRAM { return Err(Err::BadSysvar.into()); }
    {
        // the buffer's authority need not sign SetData, so whoever holds it could change the bytes after the approval:
        // hash them again here, in the same transaction as the write
        let b = buffer.try_borrow_data()?;
        if *buffer.owner != METADATA_PROGRAM || b.len() < META_HEADER || b[0] != 1 { return Err(Err::WrongBuffer.into()); }
        if meta_hash(format, &b[META_HEADER..]) != r[HASH] { return Err(Err::HashMismatch.into()); }
    }
    record.try_borrow_mut_data()?[APPROVED..].fill(0);
    // program-metadata SetData (3): encoding, compression, format, then the data source with no inline data, so the
    // data comes from the buffer. It checks the record signs and is the program's upgrade authority.
    let mut ix = vec![3u8];
    ix.extend_from_slice(format);
    let set = Instruction { program_id: METADATA_PROGRAM, data: ix, accounts: vec![
        AccountMeta::new(*metadata.key, false), AccountMeta::new_readonly(*record.key, true), AccountMeta::new(*buffer.key, false),
        AccountMeta::new_readonly(*program.key, false), AccountMeta::new_readonly(*program_data.key, false)] };
    solana_cpi::invoke_signed(&set, &[metadata.clone(), record.clone(), buffer.clone(), program.clone(), program_data.clone(), meta_program.clone()],
        &[&[b"upgrader", &r[PROGRAM], &r[OWNER], &[r[BUMP]]]])?;
    solana_msg::msg!("metadata {} written from {}", metadata.key, buffer.key);
    Ok(())
}

fn cancel(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    let [owner, record, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let r = read(program_id, record)?;
    owner_signed(&r, owner)?;
    record.try_borrow_mut_data()?[APPROVED..].fill(0);
    Ok(())
}

fn handover(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    let [owner, record, target, new_authority, loader, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
    let r = read(program_id, record)?;
    owner_signed(&r, owner)?;
    if *loader.key != LOADER { return Err(Err::BadSysvar.into()); }
    record.try_borrow_mut_data()?[APPROVED..].fill(0);
    // UpgradeableLoaderInstruction::SetAuthority; the loader refuses unless the record holds the target
    let set = Instruction { program_id: LOADER, data: 4u32.to_le_bytes().to_vec(), accounts: vec![
        AccountMeta::new(*target.key, false), AccountMeta::new_readonly(*record.key, true), AccountMeta::new_readonly(*new_authority.key, false)] };
    solana_cpi::invoke_signed(&set, &[target.clone(), record.clone(), new_authority.clone(), loader.clone()],
        &[&[b"upgrader", &r[PROGRAM], &r[OWNER], &[r[BUMP]]]])?;
    solana_msg::msg!("handed {} to {}", target.key, new_authority.key);
    Ok(())
}

/// Make `acct` a `space`-byte account owned by `owner`, at a PDA. CreateAccount refuses an address that already holds
/// lamports, and anyone can send lamports to a predictable address, so a stranger could block creation for the rent
/// of an empty account (about 0.0009 SOL). An address that is still the System program's and holds no data is taken over instead: topped up to
/// `lamports` by the payer, then allocated and assigned under the PDA's seeds.
fn create_pda<'a>(payer: &AccountInfo<'a>, acct: &AccountInfo<'a>, system: &AccountInfo<'a>, lamports: u64, space: u64, owner: &Pubkey,
              seeds: &[&[u8]]) -> ProgramResult {
    let sys = |accounts: Vec<AccountMeta>, data: Vec<u8>| Instruction { program_id: SYSTEM, accounts, data };
    let have = acct.lamports();
    if have == 0 {
        let mut d = Vec::with_capacity(52); // CreateAccount { lamports, space, owner }
        d.extend_from_slice(&0u32.to_le_bytes()); d.extend_from_slice(&lamports.to_le_bytes());
        d.extend_from_slice(&space.to_le_bytes()); d.extend_from_slice(owner.as_ref());
        return solana_cpi::invoke_signed(&sys(vec![AccountMeta::new(*payer.key, true), AccountMeta::new(*acct.key, true)], d),
            &[payer.clone(), acct.clone(), system.clone()], &[seeds]);
    }
    if have < lamports {
        let mut d = Vec::with_capacity(12); // Transfer { lamports }
        d.extend_from_slice(&2u32.to_le_bytes()); d.extend_from_slice(&(lamports - have).to_le_bytes());
        solana_cpi::invoke(&sys(vec![AccountMeta::new(*payer.key, true), AccountMeta::new(*acct.key, false)], d),
            &[payer.clone(), acct.clone(), system.clone()])?;
    }
    let mut d = Vec::with_capacity(12); // Allocate { space }
    d.extend_from_slice(&8u32.to_le_bytes()); d.extend_from_slice(&space.to_le_bytes());
    solana_cpi::invoke_signed(&sys(vec![AccountMeta::new(*acct.key, true)], d), &[acct.clone(), system.clone()], &[seeds])?;
    let mut d = Vec::with_capacity(36); // Assign { owner }
    d.extend_from_slice(&1u32.to_le_bytes()); d.extend_from_slice(owner.as_ref());
    solana_cpi::invoke_signed(&sys(vec![AccountMeta::new(*acct.key, true)], d), &[acct.clone(), system.clone()], &[seeds])
}
