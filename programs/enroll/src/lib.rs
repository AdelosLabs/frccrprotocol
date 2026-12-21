//! FR-CCR enrollment: a write-once registry entry that says "this Ed25519 address moves to this FR-CCR account".
//!
//! The Ed25519 address signs the enrollment, which is only meaningful while Ed25519 is unbroken: a rule that enforces
//! the registry (a runtime change, or a wallet program) honours entries made before its activation slot, and the
//! entry records the slot it was made in. An entry can never be overwritten, so an attacker who can forge Ed25519
//! signatures after Q-day cannot redirect an address that enrolled before it.
//!
//! The program does not check how the FR-CCR keys were made. Deriving them from the wallet's seed
//! (`frccr_core::seed_keys`) means nothing new to back up; a hardware wallet that never exports its seed enrolls an
//! account with fresh keys, signing the one transaction on the device.
//!
//! Instruction (one): data = 0u8 || label [32] || lamports u64 LE (rent for the entry, checked by the runtime).
//! Accounts: 0 owner (Ed25519 address, signer), 1 payer (signer, writable), 2 entry PDA ["enroll", owner] (writable),
//! 3 FR-CCR vault holding `label`, 4 Clock sysvar, 5 System program.
//! Entry: "FRCCRENR" || owner [32] || label [32] || vault [32] || slot u64 LE = 112 bytes.

use solana_account_info::AccountInfo;
use solana_instruction::{AccountMeta, Instruction};
use solana_program_error::{ProgramError, ProgramResult};
use solana_pubkey::Pubkey;

solana_program_entrypoint::entrypoint!(process);

pub const FRCCR: Pubkey = Pubkey::from_str_const("678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe");
pub const CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
pub const SYSTEM: Pubkey = Pubkey::from_str_const("11111111111111111111111111111111");
/// Anchor discriminator of the FR-CCR `Vault` account: SHA-256("account:Vault")[..8].
pub const VAULT_DISC: [u8; 8] = [211, 8, 232, 43, 2, 152, 117, 119];
pub const MAGIC: &[u8; 8] = b"FRCCRENR";
pub const ENTRY_LEN: usize = 8 + 32 + 32 + 32 + 8;

#[derive(Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Err { BadData = 1, NotSigner, BadEntry, NotAVault, LabelMismatch, BadClock, BadSystem, AlreadyEnrolled }
impl From<Err> for ProgramError { fn from(e: Err) -> Self { ProgramError::Custom(e as u32) } }

fn process(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() != 1 + 32 + 8 || data[0] != 0 { return Err(Err::BadData.into()); }
    let label: [u8; 32] = data[1..33].try_into().unwrap();
    let lamports = u64::from_le_bytes(data[33..41].try_into().unwrap());
    let [owner, payer, entry, vault, clock, system, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };

    if !owner.is_signer || !payer.is_signer { return Err(Err::NotSigner.into()); }
    let (pda, bump) = Pubkey::find_program_address(&[b"enroll", owner.key.as_ref()], program_id);
    if *entry.key != pda || !entry.is_writable { return Err(Err::BadEntry.into()); }
    if entry.lamports() != 0 || !entry.data_is_empty() { return Err(Err::AlreadyEnrolled.into()); }
    {
        let d = vault.try_borrow_data()?;
        if *vault.owner != FRCCR || d.len() < 40 || d[..8] != VAULT_DISC { return Err(Err::NotAVault.into()); }
        if d[8..40] != label { return Err(Err::LabelMismatch.into()); }
    }
    if *clock.key != CLOCK { return Err(Err::BadClock.into()); }
    let slot = u64::from_le_bytes(clock.try_borrow_data()?[..8].try_into().map_err(|_| Err::BadClock)?);
    if *system.key != SYSTEM { return Err(Err::BadSystem.into()); }

    // SystemInstruction::CreateAccount { lamports, space, owner }; creation fails if the address is in use
    let mut ix = Vec::with_capacity(52);
    ix.extend_from_slice(&0u32.to_le_bytes());
    ix.extend_from_slice(&lamports.to_le_bytes());
    ix.extend_from_slice(&(ENTRY_LEN as u64).to_le_bytes());
    ix.extend_from_slice(program_id.as_ref());
    let create = Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*payer.key, true), AccountMeta::new(pda, true)], data: ix };
    solana_cpi::invoke_signed(&create, &[payer.clone(), entry.clone(), system.clone()], &[&[b"enroll", owner.key.as_ref(), &[bump]]])?;

    let mut d = entry.try_borrow_mut_data()?;
    d[..8].copy_from_slice(MAGIC);
    d[8..40].copy_from_slice(owner.key.as_ref());
    d[40..72].copy_from_slice(&label);
    d[72..104].copy_from_slice(vault.key.as_ref());
    d[104..112].copy_from_slice(&slot.to_le_bytes());
    solana_msg::msg!("enrolled at slot {}", slot);
    Ok(())
}
