//! The account's state rules as pure functions: what a session may spend, what a dying attempt does to the mode,
//! and when a recovery claim may open or finish. `programs/frccr-fast` calls these on the values it reads from the
//! vault, so the rules proved here (Kani, `crates/frccr-kani/src/machine_proofs.rs`; the Lean model in
//! `proofs/lean`) are the rules the program runs. Nothing here allocates, reads a clock or touches an account.

pub const MODE_MAIN: u8 = 0;
pub const MODE_RECOVERY: u8 = 1;
pub const MODE_FROZEN: u8 = 2;

/// Why a rule refused. The program maps each to its own error code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Frozen,
    NoSession,
    Expired,
    Replay,
    OverCap,
    WrongMode,
    ClaimPending,
    NoClaim,
    NotDue,
    Exhausted,
}

/// The session fields a transfer reads. `key_set` is "the stored key is not all zeros".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Session { pub scheme: u8, pub key_set: bool, pub expires: u64, pub cap: u64, pub spent: u64, pub seq: u64 }

/// A session transfer of `lamports` at slot `now` under `scheme`. `seq` is the counter the signer used for the
/// counter-carrying schemes (Falcon, WOTS) and `None` for Ed25519, which the runtime's signature check covers.
/// On success, returns the new `spent` and the new `seq`.
pub fn spend(mode: u8, s: &Session, scheme: u8, now: u64, lamports: u64, seq: Option<u64>) -> Result<(u64, u64), Refusal> {
    if mode == MODE_FROZEN { return Err(Refusal::Frozen); }
    if s.scheme != scheme || !s.key_set { return Err(Refusal::NoSession); }
    if now > s.expires { return Err(Refusal::Expired); }
    let next_seq = match seq {
        Some(q) => { if q != s.seq { return Err(Refusal::Replay); } q.checked_add(1).ok_or(Refusal::Replay)? }
        None => s.seq,
    };
    let spent = s.spent.checked_add(lamports).ok_or(Refusal::OverCap)?;
    if spent > s.cap { return Err(Refusal::OverCap); }
    Ok((spent, next_seq))
}

/// The current attempt on a track died. `j` is that track's attempt counter, `attempts` the track length
/// (2^height). Returns the new counter, the new mode, and whether a pending claim is cleared. A device branch is not
/// a track here: the program ends the device and leaves the account's tracks alone.
pub fn die(mode: u8, recovery_track: bool, j: u32, attempts: u64) -> (u32, u8, bool) {
    let j2 = j.saturating_add(1);
    if (j2 as u64) < attempts { return (j2, mode, false); }
    (j2, if recovery_track { MODE_FROZEN } else { MODE_RECOVERY }, true)
}

/// The recovery track's attempt counter as the account enters recovery mode, by either way in: the main track running
/// out, or a finished recovery claim. A bare reveal of a recovery credential (a claim, or a recovery-key veto) exposes
/// its secret once it is sent, whether or not the program accepts it: a refused transaction still publishes its data.
/// In main mode that is harmless, because the recovery track cannot commit. In recovery mode it could commit under that
/// secret, so entering recovery mode always skips the attempt that was current. Every exposed attempt is at most the
/// current one (attempts only move forward), so the skip lands past all of them. `bare_spare` keeps room for it.
pub fn enter_recovery(rec_j: u32, attempts: u64) -> u32 {
    if (rec_j as u64).saturating_add(1) < attempts { rec_j + 1 } else { rec_j }
}

/// Whether a bare recovery reveal at attempt `j` may be accepted: it retires `j`, and two attempts must remain after
/// it, one for the skip into recovery mode and one for the rotation there. So in main mode the recovery counter never
/// passes `attempts - 2`, and `enter_recovery` always has room.
pub fn bare_spare(j: u32, attempts: u64) -> bool {
    (j as u64).saturating_add(2) < attempts
}

/// May the recovery key open a claim? It burns recovery attempt `rec_j` and must leave two after it (`bare_spare`).
pub fn may_claim(mode: u8, claim_at: u64, rec_j: u32, attempts: u64) -> Result<(), Refusal> {
    if mode != MODE_MAIN { return Err(Refusal::WrongMode); }
    if claim_at != 0 { return Err(Refusal::ClaimPending); }
    if !bare_spare(rec_j, attempts) { return Err(Refusal::Exhausted); }
    Ok(())
}

/// The slot a claim opened at `now` records (never 0, which means "no claim").
pub fn claim_slot(now: u64) -> u64 { now.max(1) }

/// May anyone finish the pending claim at slot `now`? The wait is `delay` slots from the claim.
pub fn may_finish(mode: u8, claim_at: u64, now: u64, delay: u64) -> Result<(), Refusal> {
    if mode != MODE_MAIN { return Err(Refusal::WrongMode); }
    if claim_at == 0 { return Err(Refusal::NoClaim); }
    if now < claim_at.saturating_add(delay) { return Err(Refusal::NotDue); }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const S: Session = Session { scheme: 1, key_set: true, expires: 100, cap: 50, spent: 0, seq: 7 };

    #[test]
    fn spends_within_the_cap_and_moves_the_counter() {
        assert_eq!(spend(MODE_MAIN, &S, 1, 100, 50, Some(7)), Ok((50, 8)));
        assert_eq!(spend(MODE_MAIN, &S, 1, 100, 51, Some(7)), Err(Refusal::OverCap));
        assert_eq!(spend(MODE_MAIN, &S, 1, 101, 1, Some(7)), Err(Refusal::Expired));
        assert_eq!(spend(MODE_MAIN, &S, 1, 1, 1, Some(6)), Err(Refusal::Replay));
        assert_eq!(spend(MODE_MAIN, &S, 0, 1, 1, None), Err(Refusal::NoSession));
        assert_eq!(spend(MODE_FROZEN, &S, 1, 1, 1, Some(7)), Err(Refusal::Frozen));
    }

    #[test]
    fn deaths_move_the_mode() {
        assert_eq!(die(MODE_MAIN, false, 0, 4), (1, MODE_MAIN, false));
        assert_eq!(die(MODE_MAIN, false, 3, 4), (4, MODE_RECOVERY, true));
        assert_eq!(die(MODE_RECOVERY, true, 3, 4), (4, MODE_FROZEN, true));
        // a possibly exposed recovery attempt is skipped; the last attempt was never bare-revealed, so it stays
        assert_eq!(enter_recovery(0, 4), 1);
        assert_eq!(enter_recovery(2, 4), 3);
        assert_eq!(enter_recovery(3, 4), 3);
        assert_eq!(enter_recovery(1, 4), 2); // after a claim too: a refused bare reveal may have exposed attempt 1
        assert!(bare_spare(1, 4) && !bare_spare(2, 4));
        // in main mode a bare reveal leaves j <= attempts - 2, so the skip always has room
        for j in 0..4u32 { if bare_spare(j, 4) { assert!(enter_recovery(j + 1, 4) == j + 2 && ((j + 2) as u64) < 4); } }
    }

    #[test]
    fn claims_keep_a_spare_and_wait() {
        assert_eq!(may_claim(MODE_MAIN, 0, 1, 4), Ok(()));
        assert_eq!(may_claim(MODE_MAIN, 0, 2, 4), Err(Refusal::Exhausted));
        assert_eq!(may_finish(MODE_MAIN, 5, 14, 10), Err(Refusal::NotDue));
        assert_eq!(may_finish(MODE_MAIN, 5, 15, 10), Ok(()));
        assert_eq!(claim_slot(0), 1);
    }
}
