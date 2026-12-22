//! Kani harnesses on `frccr_core::machine`, the rules `programs/frccr-fast` runs for session transfers, dying
//! attempts and recovery claims. Every input is symbolic: each property holds for all u64 and u32 values, not for
//! samples. The Lean model (`proofs/lean`) proves the same properties over whole schedules.

use frccr_core::machine::*;

fn any_session() -> Session {
    Session { scheme: kani::any(), key_set: kani::any(), expires: kani::any(), cap: kani::any(), spent: kani::any(), seq: kani::any() }
}

/// A transfer never takes `spent` past the cap, and adds exactly what it moves.
#[kani::proof]
fn spend_stays_within_cap() {
    let s = any_session();
    let (mode, scheme, now, l): (u8, u8, u64, u64) = (kani::any(), kani::any(), kani::any(), kani::any());
    let seq: Option<u64> = kani::any();
    if let Ok((spent, _)) = spend(mode, &s, scheme, now, l, seq) {
        assert!(spent <= s.cap);
        assert!(spent as u128 == s.spent as u128 + l as u128);
    }
}

/// Every refusal the program relies on: frozen, no live key, wrong scheme, past expiry, a reused counter.
#[kani::proof]
fn spend_refuses() {
    let s = any_session();
    let (mode, scheme, now, l): (u8, u8, u64, u64) = (kani::any(), kani::any(), kani::any(), kani::any());
    let seq: Option<u64> = kani::any();
    let r = spend(mode, &s, scheme, now, l, seq);
    if mode == MODE_FROZEN { assert!(r == Err(Refusal::Frozen)); }
    if !s.key_set || s.scheme != scheme { assert!(r.is_err()); }
    if now > s.expires { assert!(r.is_err()); }
    if let Some(q) = seq { if q != s.seq { assert!(r.is_err()); } }
}

/// A counter-carrying transfer moves the counter forward by one, so a counter value is accepted at most once.
#[kani::proof]
fn spend_counter_moves_forward() {
    let s = any_session();
    let (mode, scheme, now, l): (u8, u8, u64, u64) = (kani::any(), kani::any(), kani::any(), kani::any());
    let seq: Option<u64> = kani::any();
    if let Ok((_, next)) = spend(mode, &s, scheme, now, l, seq) {
        match seq {
            Some(q) => { assert!(q == s.seq); assert!(next == s.seq + 1); }
            None => assert!(next == s.seq),
        }
    }
}

/// Three transfers in a row under one grant: what leaves is never more than the cap.
#[kani::proof]
fn outflow_over_three_transfers() {
    let mut s = any_session();
    kani::assume(s.spent == 0);
    let cap = s.cap;
    let mut out: u128 = 0;
    for _ in 0..3 {
        let (now, l): (u64, u64) = (kani::any(), kani::any());
        let seq: Option<u64> = kani::any();
        let scheme = s.scheme;
        if let Ok((spent, next)) = spend(MODE_MAIN, &s, scheme, now, l, seq) {
            out += l as u128;
            s.spent = spent;
            s.seq = next;
        }
    }
    assert!(out <= cap as u128);
}

/// The cap bound is tight: a transfer can bring `spent` exactly to the cap. (Expected to fail: Kani must find it.)
#[kani::proof]
#[kani::should_panic]
fn spend_can_reach_the_cap() {
    let s = any_session();
    let (now, l): (u64, u64) = (kani::any(), kani::any());
    if let Ok((spent, _)) = spend(MODE_MAIN, &s, s.scheme, now, l, None) { assert!(spent < s.cap); }
}

/// A death moves the mode only forward (main, then recovery, then frozen), only when the track runs out, and only
/// the recovery track can freeze the account.
#[kani::proof]
fn deaths_only_move_forward() {
    let mode: u8 = kani::any();
    kani::assume(mode == MODE_MAIN || mode == MODE_RECOVERY);
    let rec = mode == MODE_RECOVERY;
    let (j, height): (u32, u8) = (kani::any(), kani::any());
    kani::assume(height <= 20);
    let attempts = 1u64 << height;
    kani::assume((j as u64) < attempts);
    let (j2, m2, clear) = die(mode, rec, j, attempts);
    assert!(j2 == j + 1);
    assert!(m2 >= mode);
    if (j2 as u64) < attempts { assert!(m2 == mode && !clear); } else { assert!(clear); }
    if m2 == MODE_FROZEN { assert!(rec); }
}

/// A claim is only opened from main with none pending, and leaves two recovery attempts after it: one for the skip into
/// recovery mode, one for the rotation.
#[kani::proof]
fn claims_keep_a_spare() {
    let (mode, at, j, attempts): (u8, u64, u32, u64) = (kani::any(), kani::any(), kani::any(), kani::any());
    if may_claim(mode, at, j, attempts).is_ok() {
        assert!(mode == MODE_MAIN && at == 0);
        assert!((j as u64) + 2 < attempts);
    }
    let now: u64 = kani::any();
    assert!(claim_slot(now) != 0);
}

/// A claim finishes only after its full wait (or never, if the wait would pass the last slot).
#[kani::proof]
fn finish_waits_the_full_delay() {
    let (mode, at, now, delay): (u8, u64, u64, u64) = (kani::any(), kani::any(), kani::any(), kani::any());
    if may_finish(mode, at, now, delay).is_ok() {
        assert!(mode == MODE_MAIN && at != 0);
        assert!((now as u128) >= core::cmp::min(at as u128 + delay as u128, u64::MAX as u128));
    }
}

/// Entering recovery mode lands past every attempt a bare reveal could have exposed. A bare reveal is only accepted at
/// an attempt with `bare_spare`, so in main mode the counter is at most attempts - 2, and every exposed attempt is at
/// most the counter. The skip then gives a valid attempt strictly above all of them.
#[kani::proof]
fn recovery_starts_past_every_exposed_attempt() {
    let (j, e, attempts): (u32, u32, u64) = (kani::any(), kani::any(), kani::any());
    kani::assume(attempts >= 3 && attempts <= 1 << 20);
    kani::assume((j as u64) + 2 <= attempts); // main mode: j <= attempts - 2
    kani::assume(e <= j); // an exposed attempt was current at some point, and attempts only move forward
    let r = enter_recovery(j, attempts);
    assert!(r > e && (r as u64) < attempts);
}
