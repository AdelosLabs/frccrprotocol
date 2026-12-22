//! Instructions of the FR-CCR program (programs/frccr/src/lib.rs, `#[program] mod frccr`). Each builder writes the
//! instruction's Anchor arguments in declaration order, Borsh-encoded: little-endian integers, `Vec<T>` as a u32
//! count then the items. `tests/wire.rs` checks the bytes against client/frccr.mjs.

use crate::sol::{disc, find_pda, pubkey, Ix, Meta, Pubkey, SYSTEM};
use frccr_core as fr;
use fr::{Digest, Params};

pub const PROGRAM_ID: &str = "678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe";
pub fn program() -> Pubkey { pubkey(PROGRAM_ID).expect("invariant: PROGRAM_ID is a valid address") }
const COMPUTE_BUDGET: Pubkey = fr::COMPUTE_BUDGET;

/// The account's address: the PDA of seeds ["frccr", label] (programs/frccr `Register`, `seeds = [SEED, label]`).
pub fn vault_address(program: &Pubkey, label: &[u8; 32]) -> Result<Pubkey, String> {
    find_pda(&[b"frccr", label], program).map(|(a, _)| a).ok_or_else(|| "no off-curve address for this label".into())
}

pub fn register(program: &Pubkey, vault: &Pubkey, payer: &Pubkey, label: &[u8; 32], p: &Params, main_root: &Digest, rec_root: &Digest) -> Ix {
    let mut data = disc("register").to_vec();
    data.extend_from_slice(label);
    data.extend_from_slice(&p.encode());
    data.extend_from_slice(main_root);
    data.extend_from_slice(rec_root);
    Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::ws(*payer), Meta::r(SYSTEM)], data }
}

pub fn commit(program: &Pubkey, vault: &Pubkey, payer: &Pubkey, track: u8, i: u64, j: u32, digest: &Digest) -> Ix {
    let mut data = disc("commit").to_vec();
    data.push(track);
    data.extend_from_slice(&i.to_le_bytes());
    data.extend_from_slice(&j.to_le_bytes());
    data.extend_from_slice(digest);
    Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::ws(*payer), Meta::r(SYSTEM)], data }
}

/// `votes` are vote accounts passed as the finality witness; `remaining` the accounts the action itself touches.
#[allow(clippy::too_many_arguments)]
pub fn reveal(program: &Pubkey, vault: &Pubkey, track: u8, i: u64, j: u32, s: &Digest, hd: &Digest, path: &[Digest],
              action: &[u8], remaining: &[Meta], votes: &[Pubkey]) -> Result<Ix, String> {
    let n_path = u32::try_from(path.len()).map_err(|_| "path too long")?;
    let n_action = u32::try_from(action.len()).map_err(|_| "action too long")?;
    let n_votes = u8::try_from(votes.len()).map_err(|_| "more than 255 vote witnesses")?;
    let mut data = disc("reveal").to_vec();
    data.push(track);
    data.extend_from_slice(&i.to_le_bytes());
    data.extend_from_slice(&j.to_le_bytes());
    data.extend_from_slice(s);
    data.extend_from_slice(hd);
    data.extend_from_slice(&n_path.to_le_bytes());
    for p in path { data.extend_from_slice(p); }
    data.extend_from_slice(&n_action.to_le_bytes());
    data.extend_from_slice(action);
    data.push(n_votes);
    let mut accounts = vec![Meta::w(*vault)];
    accounts.extend(votes.iter().map(|v| Meta::r(*v)));
    accounts.extend_from_slice(remaining);
    Ok(Ix { program: *program, accounts, data })
}

/// The fast path (programs/frccr `session_transfer`): the live Ed25519 session key signs, and moves `lamports` to `to`
/// within its cap and before its expiry. One transaction, no commit and no reveal.
pub fn session_transfer(program: &Pubkey, vault: &Pubkey, session: &Pubkey, to: &Pubkey, lamports: u64) -> Ix {
    let mut data = disc("session_transfer").to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    Ix { program: *program, accounts: vec![Meta::w(*vault), Meta { key: *session, signer: true, writable: false }, Meta::w(*to)], data }
}

/// Hash-only quick pay (programs/frccr `session_transfer_wots`): `sig` is leaf `seq - base`'s one-time signature of
/// `wots_msg(program, label, epoch, seq, to, lamports)` and `path` its 320-byte proof under the granted root. About
/// 2.5 KB, so it travels in a version 1 transaction; any relayer may submit it.
pub fn session_transfer_wots(program: &Pubkey, vault: &Pubkey, to: &Pubkey, lamports: u64, seq: u64, sig: &[u8], path: &[u8]) -> Result<Ix, String> {
    let n_sig = u32::try_from(sig.len()).map_err(|_| "signature too long")?;
    let n_path = u32::try_from(path.len()).map_err(|_| "path too long")?;
    let mut data = disc("session_transfer_wots").to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&seq.to_le_bytes());
    data.extend_from_slice(&n_sig.to_le_bytes());
    data.extend_from_slice(sig);
    data.extend_from_slice(&n_path.to_le_bytes());
    data.extend_from_slice(path);
    Ok(Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::w(*to)], data })
}

/// The fast path with a Falcon-512 session key (programs/frccr `session_transfer_falcon`): no signer besides the fee
/// payer; `sig` signs `falcon_session_msg(program, label, epoch, seq, to, lamports)` and `prepared` is the prepared
/// key (crates/frccr-fnvrfy `prepare`) whose hash was granted. About 2 KB, so it travels in a version 1 transaction.
pub fn session_transfer_falcon(program: &Pubkey, vault: &Pubkey, to: &Pubkey, lamports: u64, seq: u64, prepared: &[u8], sig: &[u8]) -> Result<Ix, String> {
    let n_pk = u32::try_from(prepared.len()).map_err(|_| "prepared key too long")?;
    let n_sig = u32::try_from(sig.len()).map_err(|_| "signature too long")?;
    let mut data = disc("session_transfer_falcon").to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&seq.to_le_bytes());
    data.extend_from_slice(&n_pk.to_le_bytes());
    data.extend_from_slice(prepared);
    data.extend_from_slice(&n_sig.to_le_bytes());
    data.extend_from_slice(sig);
    Ok(Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::w(*to)], data })
}

pub fn migrate(program: &Pubkey, vault: &Pubkey, payer: &Pubkey) -> Ix {
    Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::ws(*payer), Meta::r(SYSTEM)], data: disc("migrate").to_vec() }
}

/// Apply any due death without doing anything else (programs/frccr `poke`). Permissionless; a wallet never needs it,
/// because every commit and reveal applies deaths first, but it lets anyone settle an account's mode.
pub fn poke(program: &Pubkey, vault: &Pubkey) -> Ix {
    Ix { program: *program, accounts: vec![Meta::w(*vault)], data: disc("poke").to_vec() }
}

/// Start a recovery claim (programs/frccr `recovery_claim`) with the recovery track's credential for attempt (i, j).
pub fn recovery_claim(program: &Pubkey, vault: &Pubkey, i: u64, j: u32, s: &Digest, hd: &Digest, path: &[Digest]) -> Result<Ix, String> {
    let n_path = u32::try_from(path.len()).map_err(|_| "path too long")?;
    let mut data = disc("recovery_claim").to_vec();
    data.extend_from_slice(&i.to_le_bytes());
    data.extend_from_slice(&j.to_le_bytes());
    data.extend_from_slice(s);
    data.extend_from_slice(hd);
    data.extend_from_slice(&n_path.to_le_bytes());
    for p in path { data.extend_from_slice(p); }
    Ok(Ix { program: *program, accounts: vec![Meta::w(*vault)], data })
}

/// Veto (programs/frccr `veto`) with the recovery key: a bare reveal of the recovery track's credential for attempt
/// (i, j). It cancels the held action and any heir claim and locks the account until the recovery key sets new keys.
/// The program refuses it from any other track, while a claim is pending, and without two attempts after it; main
/// and device keys veto with `Kind::Veto`, a committed action.
pub fn veto(program: &Pubkey, vault: &Pubkey, track: u8, i: u64, j: u32, s: &Digest, hd: &Digest, path: &[Digest]) -> Result<Ix, String> {
    let n_path = u32::try_from(path.len()).map_err(|_| "path too long")?;
    let mut data = disc("veto").to_vec();
    data.push(track);
    data.extend_from_slice(&i.to_le_bytes());
    data.extend_from_slice(&j.to_le_bytes());
    data.extend_from_slice(s);
    data.extend_from_slice(hd);
    data.extend_from_slice(&n_path.to_le_bytes());
    for p in path { data.extend_from_slice(p); }
    Ok(Ix { program: *program, accounts: vec![Meta::w(*vault)], data })
}

/// Finish a recovery claim whose wait is over (programs/frccr `recovery_finish`). Permissionless.
pub fn recovery_finish(program: &Pubkey, vault: &Pubkey) -> Ix {
    Ix { program: *program, accounts: vec![Meta::w(*vault)], data: disc("recovery_finish").to_vec() }
}

/// Compute budget program, SetComputeUnitPrice (instruction 3): a priority fee in micro-lamports per compute unit.
pub fn cu_price(micro_lamports: u64) -> Ix {
    let mut data = vec![3u8];
    data.extend_from_slice(&micro_lamports.to_le_bytes());
    Ix { program: COMPUTE_BUDGET, accounts: vec![], data }
}

/// System program, Transfer (instruction 2): funding an account in setup and tests.
pub fn transfer(from: &Pubkey, to: &Pubkey, lamports: u64) -> Ix {
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    Ix { program: SYSTEM, accounts: vec![Meta::ws(*from), Meta::w(*to)], data }
}

/// The accounts an action touches, in the order the program consumes them from `remaining_accounts` (programs/frccr
/// `execute`): a transfer's recipient, a tip's recipient (the relayer, here the fee payer), an invoked program and its
/// accounts; a batch concatenates its items; Solo appends the instructions sysvar; Bound appends its watched accounts. Never a signer: only the vault's PDA
/// signs for an invoke.
pub fn remaining(kind: &fr::Kind, payer: &Pubkey) -> Vec<Meta> {
    match kind {
        fr::Kind::Batch(items) => items.iter().flat_map(|k| remaining(k, payer)).collect(),
        // the program checks the transaction through the instructions sysvar, passed last
        fr::Kind::Solo(inner) => { let mut v = remaining(inner, payer); v.push(Meta::r(fr::INSTRUCTIONS_SYSVAR)); v }
        // the inner action's accounts, then each watched account in the order of its expectation (programs/frccr
        // `execute` splits them off the end)
        fr::Kind::Bound { expect, inner } => { let mut v = remaining(inner, payer); v.extend(expect.iter().map(|e| Meta::r(e.account))); v }
        fr::Kind::Tip { .. } => vec![Meta::w(*payer)],
        fr::Kind::Transfer { to, .. } => vec![Meta::w(*to)],
        fr::Kind::Invoke { program, metas, .. } => {
            let mut v = vec![Meta::r(*program)];
            v.extend(metas.iter().map(|m| Meta { key: m.pubkey, signer: false, writable: m.is_writable }));
            v
        }
        _ => vec![],
    }
}

/// Execute a held action once its hold is over (programs/frccr `execute_held`): the action's bytes, exactly as they
/// were revealed, and the accounts it touches. Anyone may send it.
pub fn execute_held(program: &Pubkey, vault: &Pubkey, action: &[u8], remaining: &[Meta]) -> Result<Ix, String> {
    let n = u32::try_from(action.len()).map_err(|_| "action too long")?;
    let mut data = disc("execute_held").to_vec();
    data.extend_from_slice(&n.to_le_bytes());
    data.extend_from_slice(action);
    let mut accounts = vec![Meta::w(*vault)];
    accounts.extend_from_slice(remaining);
    Ok(Ix { program: *program, accounts, data })
}

/// Veto with a hash chain (programs/frccr `veto_chain`): `who` 0 or 1 is a guardian, who pays the account its veto
/// deposit from `payer`; 2 is the duress code. `x` is the chain's next credential.
pub fn veto_chain(program: &Pubkey, vault: &Pubkey, payer: &Pubkey, who: u8, x: &Digest) -> Ix {
    let mut data = disc("veto_chain").to_vec();
    data.push(who);
    data.extend_from_slice(x);
    Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::ws(*payer), Meta::r(SYSTEM)], data }
}

/// Start an heir's claim (programs/frccr `heir_claim`) with the heir chain's next credential.
pub fn heir_claim(program: &Pubkey, vault: &Pubkey, x: &Digest) -> Ix {
    let mut data = disc("heir_claim").to_vec();
    data.extend_from_slice(x);
    Ix { program: *program, accounts: vec![Meta::w(*vault)], data }
}

/// Pay the heir once a claim's wait is over (programs/frccr `heir_finish`). Anyone may send it.
pub fn heir_finish(program: &Pubkey, vault: &Pubkey, heir: &Pubkey) -> Ix {
    Ix { program: *program, accounts: vec![Meta::w(*vault), Meta::w(*heir)], data: disc("heir_finish").to_vec() }
}
