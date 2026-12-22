//! Detection from the owner's own devices (docs/GUARD.md section 5): no watchtower, no third party. Every wallet start
//! reads the account and turns what the chain shows into plain alarms, each with one thing to do about it (a veto).
//!
//! The chain cannot say which device did what, so an alarm is worded as "not from this device" only where this device
//! can tell: a held action is this device's if its bytes are among the actions this device sent.

use frccr_core::guard::{self, View};

/// Where the guard region starts in a vault of the current layout (programs/frccr `Vault`).
pub const GUARD_AT: usize = crate::VAULT_LEN_CLAIM;
const _: () = assert!(GUARD_AT == 1200);

/// The guard bytes of a vault, or None for a vault from before the guard (`migrate` grows it).
pub fn guard_region(vault: &[u8]) -> Option<&[u8]> { vault.get(GUARD_AT..GUARD_AT + guard::LEN) }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Alarm {
    /// Tries at the current step were used up without an action: someone is trying keys, or another of the owner's
    /// devices failed. Each try cost whoever made it a deposit, which stays in the account.
    TriesUsed { track: u8, n: u32 },
    /// An action outside the policy is waiting to execute at slot `mature`. `mine`: this device sent it.
    Held { mine: bool, mature: u64 },
    /// A recovery claim is running: the account moves to the recovery key after the wait unless the main key acts.
    RecoveryClaim { started: u64 },
    /// An heir's claim is running: the heir is paid after the wait unless the owner acts.
    HeirClaim { started: u64, due: u64 },
    /// The account is locked (a recovery or emergency-code veto). `duress`: the emergency code has been used.
    Locked { duress: bool },
    /// A guardian has vetoed `times` times since being named.
    GuardianVetoed { guardian: u8, times: u32 },
}

/// The alarms for vault bytes `vault` (account data as read), seen by a device whose sent actions are `mine`.
pub fn alarms(vault: &[u8], mine: &[Vec<u8>]) -> Vec<Alarm> {
    let mut out = Vec::new();
    let Some(v) = crate::decode_vault(vault) else { return out };
    if v.main.j > 0 { out.push(Alarm::TriesUsed { track: frccr_core::TRACK_MAIN, n: v.main.j }); }
    if v.rec.j > 0 { out.push(Alarm::TriesUsed { track: frccr_core::TRACK_RECOVERY, n: v.rec.j }); }
    if let Some(c) = crate::decode_claim(vault).filter(|c| *c != 0) { out.push(Alarm::RecoveryClaim { started: c }); }
    let Some(g) = guard_region(vault) else { return out };
    let g = View(g);
    for d in 0..guard::DEVICES {
        if let Some((_, j, _)) = g.device(d) { if j > 0 { out.push(Alarm::TriesUsed { track: guard::TRACK_DEVICE0 + d as u8, n: j }); } }
    }
    if let Some((digest, mature, _)) = g.held() {
        out.push(Alarm::Held { mine: mine.iter().any(|a| guard::held_digest(a) == digest), mature });
    }
    if let Some((_, _, _, wait, at)) = g.heir() { if at != 0 { out.push(Alarm::HeirClaim { started: at, due: at.saturating_add(wait) }); } }
    if g.locked() { out.push(Alarm::Locked { duress: g.duress().is_some_and(|(_, uses)| uses > 0) }); }
    for k in 0..2 { if let Some((_, uses)) = g.guardian(k) { if uses > 0 { out.push(Alarm::GuardianVetoed { guardian: k as u8, times: uses }); } } }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use frccr_core::Kind;

    fn vault_with(guard_bytes: &[u8], main_j: u32) -> Vec<u8> {
        let p = frccr_core::Params { cluster: [7; 32], a_log2: 2, m: 2, dcom: 4, drev: 20, d0: 1, g: 1, cap: 2 };
        let t = crate::Track { i: 0, j: 0, root: [1; 48] };
        let v = crate::Vault { label: [2; 32], params: p, epoch: 0, mode: 0, main: crate::Track { j: main_j, ..t }, rec: t,
                               open_at: crate::NONE, c: vec![], recent: vec![[0; 16]; 32] };
        let mut b = crate::encode_vault(&v);
        b.resize(GUARD_AT, 0);
        b.extend_from_slice(guard_bytes);
        b
    }

    #[test]
    fn quiet_account_no_alarms() {
        assert!(alarms(&vault_with(&[0u8; guard::LEN], 0), &[]).is_empty());
    }

    #[test]
    fn held_mine_and_not_mine() {
        let mut g = vec![0u8; guard::LEN];
        guard::apply(&mut g, &Kind::SetPolicy { cap: 1, window: 10, hold: 5, d0: 0, allow: vec![], off: false }).unwrap();
        guard::hold(&mut g, b"tau", 100, 0).unwrap();
        let b = vault_with(&g, 2);
        let a = alarms(&b, &[b"tau".to_vec()]);
        assert!(a.contains(&Alarm::Held { mine: true, mature: 105 }) && a.contains(&Alarm::TriesUsed { track: 0, n: 2 }), "{a:?}");
        assert!(alarms(&b, &[]).contains(&Alarm::Held { mine: false, mature: 105 }));
    }

    #[test]
    fn duress_lock_and_guardian() {
        let seed = [3u8; 48];
        let mut g = vec![0u8; guard::LEN];
        guard::apply(&mut g, &Kind::SetDuress { tip: guard::chain_tip(&seed) }).unwrap();
        guard::apply(&mut g, &Kind::SetGuardians { tips: [guard::chain_tip(&seed), [0; 48]], deposit: 0 }).unwrap();
        guard::veto(&mut g, guard::Vetoer::Guardian(0), Some(&guard::chain_credential(&seed, 0).unwrap())).unwrap();
        guard::veto(&mut g, guard::Vetoer::Duress, Some(&guard::chain_credential(&seed, 0).unwrap())).unwrap();
        let a = alarms(&vault_with(&g, 0), &[]);
        assert!(a.contains(&Alarm::Locked { duress: true }) && a.contains(&Alarm::GuardianVetoed { guardian: 0, times: 1 }), "{a:?}");
    }
}
