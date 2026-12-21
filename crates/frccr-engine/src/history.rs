//! An account's history in the holder's terms: each transaction that touched the account, read from a provider and
//! named by what it did. Bookkeeping (commitments, the layout update) and refused transactions are left out; they move
//! nothing the holder asked to move. Everything here is read from untrusted providers and only ever displayed.

use crate::rpc::{Rpc, Tx};
use crate::sol::{b58, disc, Pubkey};
use frccr_core as fr;

/// What one transaction did to the account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// The hash-only key moved `lamports` to `to` (a reveal of a transfer, or the transfers of a batch).
    Sent { to: Option<Pubkey>, lamports: u64, payments: u32 },
    /// A session key paid `lamports` to `to` in one transaction.
    QuickPaid { to: Pubkey, lamports: u64 },
    /// Someone else's transaction raised the account's balance.
    Received { from: Option<Pubkey>, lamports: u64 },
    /// A session key was granted a cap.
    QuickOn { cap: u64 },
    QuickOff,
    /// New keys were installed.
    KeysChanged,
    /// A recovery claim was started or finished.
    RecoveryStarted,
    RecoveryFinished,
    /// Any other action the hash-only key revealed.
    OtherAction,
}

#[derive(Clone, Debug)]
pub struct Entry { pub signature: String, pub slot: u64, pub time: Option<i64>, pub event: Event }

/// Read the transactions above `until` (a signature already shown, or None), newest first, and name each one.
/// At most `limit` signatures are read, each one transaction lookup.
pub fn read(rpc: &Rpc, program: &Pubkey, vault: &Pubkey, limit: usize, until: Option<&str>) -> Result<Vec<Entry>, String> {
    let sigs = rpc.signatures(&b58(vault), limit, until)?;
    let mut out = Vec::new();
    for s in sigs.iter().filter(|s| s.err.is_none()) {
        let Some(tx) = rpc.transaction(&s.signature)? else { continue };
        if let Some(event) = classify(&tx, program, vault) {
            out.push(Entry { signature: s.signature.clone(), slot: s.slot, time: tx.block_time.or(s.block_time), event });
        }
    }
    Ok(out)
}

/// Name what `tx` did to `vault`, or None for bookkeeping and refused transactions.
pub fn classify(tx: &Tx, program: &Pubkey, vault: &Pubkey) -> Option<Event> {
    if tx.meta.err.is_some() { return None; }
    let keys: Vec<Option<Pubkey>> = tx.transaction.message.account_keys.iter().map(|k| crate::sol::pubkey(k).ok()).collect();
    let me = keys.iter().position(|k| k.as_ref() == Some(vault))?;
    let delta = |i: usize| -> i128 {
        i128::from(*tx.meta.post_balances.get(i).unwrap_or(&0)) - i128::from(*tx.meta.pre_balances.get(i).unwrap_or(&0))
    };
    let prog = b58(program);
    let ours: Vec<_> = tx.transaction.message.instructions.iter()
        .filter(|ix| tx.transaction.message.account_keys.get(usize::from(ix.program_id_index)) == Some(&prog))
        .collect();
    let key_at = |ix: &crate::rpc::TxInstruction, n: usize| ix.accounts.get(n).and_then(|&a| keys.get(usize::from(a)).copied().flatten());

    for ix in &ours {
        let Ok(data) = bs58::decode(&ix.data).into_vec() else { continue };
        let (Some(head), rest) = (data.get(..8), data.get(8..).unwrap_or(&[])) else { continue };
        if head == disc("session_transfer_falcon") || head == disc("session_transfer_wots") || head == disc("session_transfer") {
            let lamports = u64::from_le_bytes(rest.get(..8)?.try_into().ok()?);
            let to = if head == disc("session_transfer") { key_at(ix, 2) } else { key_at(ix, 1) }?;
            return Some(Event::QuickPaid { to, lamports });
        }
        if head == disc("recovery_claim") { return Some(Event::RecoveryStarted); }
        if head == disc("recovery_finish") { return Some(Event::RecoveryFinished); }
        if head == disc("reveal") { return Some(reveal_event(rest).unwrap_or(Event::OtherAction)); }
    }
    if !ours.is_empty() { return None; } // commitments, the layout update, pokes: bookkeeping

    // not our program: a payment in, if the balance rose
    let d = delta(me);
    if d <= 0 { return None; }
    let from = (0..keys.len()).filter(|&i| i != me && delta(i) < 0).min_by_key(|&i| delta(i)).and_then(|i| keys.get(i).copied().flatten());
    Some(Event::Received { from, lamports: u64::try_from(d).ok()? })
}

/// The action bytes every successful reveal in `tx` carried, exactly as revealed (a held action is executed with
/// these). Other instructions and refused transactions give nothing.
pub fn revealed_actions(tx: &Tx, program: &Pubkey) -> Vec<Vec<u8>> {
    if tx.meta.err.is_some() { return vec![]; }
    let prog = b58(program);
    tx.transaction.message.instructions.iter()
        .filter(|ix| tx.transaction.message.account_keys.get(usize::from(ix.program_id_index)) == Some(&prog))
        .filter_map(|ix| bs58::decode(&ix.data).into_vec().ok())
        .filter_map(|d| (d.get(..8)? == disc("reveal")).then(|| reveal_action(d.get(8..)?)).flatten())
        .collect()
}

/// The raw action bytes in a reveal's arguments (after the discriminator).
fn reveal_action(b: &[u8]) -> Option<Vec<u8>> {
    const N: usize = 48;
    let mut p = 1 + 8 + 4 + N + N;
    let n_path = u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?) as usize;
    p = p.checked_add(4)?.checked_add(n_path.checked_mul(N)?)?;
    let n_action = u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?) as usize;
    p += 4;
    Some(b.get(p..p.checked_add(n_action)?)?.to_vec())
}

/// Decode a reveal's arguments after the discriminator and name its action.
fn reveal_event(b: &[u8]) -> Option<Event> {
    const N: usize = 48;
    // track u8, i u64, j u32, secret, head, then the path as a u32 count of digests
    let mut p = 1 + 8 + 4 + N + N;
    let n_path = u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?) as usize;
    p = p.checked_add(4)?.checked_add(n_path.checked_mul(N)?)?;
    let n_action = u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?) as usize;
    p += 4;
    let action = fr::Action::decode(b.get(p..p.checked_add(n_action)?)?).ok()?;
    Some(name_kind(&action.kind))
}

/// Name an action for the ledger. Wrappers the wallet adds (a Solo or Bound around it, a Tip beside it in a Batch) are
/// looked through, so a Quick pay grant sent with its tip still reads as "Quick pay turned on".
fn name_kind(k: &fr::Kind) -> Event {
    match k {
        fr::Kind::Transfer { to, lamports } => Event::Sent { to: Some(*to), lamports: *lamports, payments: 1 },
        fr::Kind::Solo(inner) | fr::Kind::Bound { inner, .. } => name_kind(inner),
        fr::Kind::Batch(ks) => {
            let pays: Vec<_> = ks.iter().filter_map(|k| match k { fr::Kind::Transfer { to, lamports } => Some((*to, *lamports)), _ => None }).collect();
            if pays.is_empty() {
                let rest: Vec<_> = ks.iter().filter(|k| !matches!(k, fr::Kind::Tip { .. } | fr::Kind::Noop)).collect();
                return match rest.as_slice() { [one] => name_kind(one), _ => Event::OtherAction };
            }
            let total = pays.iter().map(|p| p.1).fold(0u64, u64::saturating_add);
            let to = if pays.len() == 1 { pays.first().map(|p| p.0) } else { None };
            Event::Sent { to, lamports: total, payments: u32::try_from(pays.len()).unwrap_or(u32::MAX) }
        }
        fr::Kind::SessionGrant { cap, .. } | fr::Kind::SessionGrantFalcon { cap, .. } | fr::Kind::SessionGrantWots { cap, .. } => Event::QuickOn { cap: *cap },
        fr::Kind::SessionRevoke => Event::QuickOff,
        fr::Kind::Rotate { .. } => Event::KeysChanged,
        _ => Event::OtherAction,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ix;
    use crate::rpc::{TxBody, TxInstruction, TxMessage, TxMeta};

    const PROGRAM: Pubkey = [9; 32];
    const VAULT: Pubkey = [1; 32];
    const PAYER: Pubkey = [2; 32];
    const TO: Pubkey = [3; 32];

    fn action(kind: fr::Kind) -> Vec<u8> {
        fr::Action { cluster: [0; 32], program: PROGRAM, label: [0; 32], epoch: 0, track: 0, i: 4, request_id: [7; 16],
                     next_root: [0; 48], kind }.encode()
    }

    /// A transaction with these keys calling PROGRAM with `data` over `accounts`, and these balance changes.
    fn tx(keys: &[Pubkey], ix_accounts: Vec<u8>, data: Option<Vec<u8>>, deltas: &[i64]) -> Tx {
        let mut account_keys: Vec<String> = keys.iter().map(|k| b58(k)).collect();
        account_keys.push(b58(&PROGRAM));
        let instructions = data.map(|d| vec![TxInstruction { program_id_index: u8::try_from(keys.len()).unwrap(), accounts: ix_accounts, data: bs58::encode(d).into_string() }]).unwrap_or_default();
        let pre: Vec<u64> = keys.iter().map(|_| 100_000_000).chain([1]).collect();
        let post: Vec<u64> = pre.iter().zip(deltas.iter().chain([0i64].iter().cycle())).map(|(p, d)| p.checked_add_signed(*d).unwrap()).collect();
        Tx { slot: 5, block_time: Some(1), transaction: TxBody { message: TxMessage { account_keys, instructions } },
             meta: TxMeta { err: None, fee: 5000, pre_balances: pre, post_balances: post } }
    }

    fn reveal_data(kind: fr::Kind) -> Vec<u8> {
        let path = vec![[5u8; 48]; 16];
        ix::reveal(&PROGRAM, &VAULT, 0, 4, 2, &[6; 48], &[8; 48], &path, &action(kind), &[], &[]).unwrap().data
    }

    #[test]
    fn a_reveal_is_named_by_its_action() {
        let t = tx(&[PAYER, VAULT, TO], vec![1, 2], Some(reveal_data(fr::Kind::Transfer { to: TO, lamports: 1_000_000 })), &[-5000, -1_000_000, 1_000_000]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::Sent { to: Some(TO), lamports: 1_000_000, payments: 1 }));
        let t = tx(&[PAYER, VAULT], vec![1], Some(reveal_data(fr::Kind::SessionGrantFalcon { pk_hash: [4; 32], expires_slot: 9, cap: 10_000_000 })), &[-5000]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::QuickOn { cap: 10_000_000 }));
        let t = tx(&[PAYER, VAULT], vec![1], Some(reveal_data(fr::Kind::SessionRevoke)), &[-5000]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::QuickOff));
        let batch = fr::Kind::Batch(vec![fr::Kind::Transfer { to: TO, lamports: 3 }, fr::Kind::Transfer { to: PAYER, lamports: 4 }]);
        let t = tx(&[PAYER, VAULT, TO], vec![1, 2, 0], Some(reveal_data(batch)), &[-4996, -7, 3]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::Sent { to: None, lamports: 7, payments: 2 }));
    }

    #[test]
    fn quick_pay_commits_payments_in_and_refusals() {
        let prepared = vec![0u8; 1088];
        let d = ix::session_transfer_falcon(&PROGRAM, &VAULT, &TO, 1_000_000, 3, &prepared, &[1; 666]).unwrap().data;
        let t = tx(&[PAYER, VAULT, TO], vec![1, 2], Some(d), &[-5000, -1_000_000, 1_000_000]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::QuickPaid { to: TO, lamports: 1_000_000 }));
        // a commitment is bookkeeping, even though the deposit raises the balance
        let c = ix::commit(&PROGRAM, &VAULT, &PAYER, 0, 4, 2, &[1; 48]).data;
        assert_eq!(classify(&tx(&[PAYER, VAULT], vec![1, 0], Some(c), &[-15_005_000, 15_000_000]), &PROGRAM, &VAULT), None);
        // someone else's plain transfer in
        let t = tx(&[TO, VAULT], vec![], None, &[-2_005_000, 2_000_000]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::Received { from: Some(TO), lamports: 2_000_000 }));
        // a refused transaction moved nothing
        let mut t = tx(&[TO, VAULT], vec![], None, &[-5000, 0]);
        t.meta.err = Some(serde_json::json!({"InstructionError": [0, "Custom"]}));
        assert_eq!(classify(&t, &PROGRAM, &VAULT), None);
        // a reveal too short to decode is still ours: an action, not a payment in
        let t = tx(&[PAYER, VAULT], vec![1], Some(sol_disc_only("reveal")), &[-5000]);
        assert_eq!(classify(&t, &PROGRAM, &VAULT), Some(Event::OtherAction));
    }

    fn sol_disc_only(name: &str) -> Vec<u8> { disc(name).to_vec() }

    #[test]
    fn a_wrapped_grant_still_reads_as_quick_pay() {
        let grant = fr::Kind::SessionGrantWots { root: [1; 32], expires_slot: 9, cap: 2_000_000_000 };
        let k = fr::Kind::Batch(vec![grant.clone(), fr::Kind::Tip { lamports: 5_000 }]);
        assert_eq!(name_kind(&k), Event::QuickOn { cap: 2_000_000_000 });
        assert_eq!(name_kind(&fr::Kind::Solo(Box::new(k))), Event::QuickOn { cap: 2_000_000_000 });
        let two = fr::Kind::Batch(vec![grant, fr::Kind::SessionRevoke]);
        assert_eq!(name_kind(&two), Event::OtherAction);
    }
}
