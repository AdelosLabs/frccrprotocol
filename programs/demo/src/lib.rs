//! A program that only says which version it is. Its upgrade authority is the PDA of an FR-CCR account, so the only
//! way to upgrade it is a hash-only FR-CCR action (commit, then reveal) calling the upgradeable loader.
use solana_account_info::AccountInfo;
use solana_program_error::ProgramResult;
use solana_pubkey::Pubkey;

#[cfg(not(feature = "v2"))]
const VERSION: &str = "frccr-demo v1";
#[cfg(feature = "v2")]
const VERSION: &str = "frccr-demo v2: upgraded by a hash-only FR-CCR account";

solana_program_entrypoint::entrypoint!(process);

fn process(_program_id: &Pubkey, _accounts: &[AccountInfo], _data: &[u8]) -> ProgramResult {
    solana_msg::msg!("{}", VERSION);
    Ok(())
}
