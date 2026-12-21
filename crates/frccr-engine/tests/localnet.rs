//! The engine end to end on a local validator running programs/frccr (scripts/up.sh): enroll an account, then run
//! requests through commit, wait and reveal, and check their effects on chain. Two "finalized providers" point at
//! the same validator, so Rule D's agreement is exercised but not its disagreement (that is engine::tests).
//!
//!   RPC=http://127.0.0.1:8999 cargo test -p frccr-engine --test localnet -- --ignored --nocapture

use ed25519_dalek::SigningKey;
use frccr_core as fr;
use frccr_engine::{enroll, ix, sol, Engine, Options, Providers, Request, Step};
use frccr_engine::rpc::Rpc;
use frccr_wallet::Wallet;
use sha2::{Digest, Sha256};
use std::time::{Duration, Instant};

fn url() -> String { std::env::var("RPC").unwrap_or_else(|_| "http://127.0.0.1:8999".into()) }

/// The localnet parameters of the JavaScript suite: 4 attempts, 2 places per window, a 6-slot window.
fn params() -> fr::Params {
    fr::Params { cluster: Sha256::digest(b"solana-localnet").into(), a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 }
}

fn funded(rpc: &Rpc, sol_amount: u64) -> SigningKey {
    let sk = SigningKey::from_bytes(&sol::random());
    let addr = sol::b58(&sk.verifying_key().to_bytes());
    rpc.airdrop(&addr, sol_amount * 1_000_000_000).expect("airdrop");
    let t = Instant::now();
    while rpc.balance(&addr).unwrap_or(0) == 0 {
        assert!(t.elapsed() < Duration::from_secs(30), "airdrop did not arrive");
        std::thread::sleep(Duration::from_millis(300));
    }
    sk
}

fn engine(rpc_url: &str, payer: &SigningKey) -> (Engine, [u8; 32]) { engine_with(rpc_url, payer, sol::random(), true) }

/// An engine for `main_key`; `enroll_it` registers the account (a second device of the same owner does not).
fn engine_with(rpc_url: &str, payer: &SigningKey, main_key: fr::Key, enroll_it: bool) -> (Engine, [u8; 32]) {
    engine_opts(rpc_url, payer, main_key, enroll_it, Options::default())
}

/// `engine_with` under chosen options (a wallet that pays its fee payer back runs with `reimburse` on).
fn engine_opts(rpc_url: &str, payer: &SigningKey, main_key: fr::Key, enroll_it: bool, opt: Options) -> (Engine, [u8; 32]) {
    let rpc = Rpc::new("local", rpc_url);
    let rec_key: fr::Key = sol::random();
    let label = fr::label(&main_key);
    let program = ix::program();
    let mut w = Wallet::new(main_key, label, fr::TRACK_MAIN, params(), program);
    let mut r = Wallet::new(rec_key, label, fr::TRACK_RECOVERY, params(), program);
    let vault = if enroll_it { enroll(&mut w, &mut r, payer, &rpc, 5_000_000_000).expect("enroll") }
                else { ix::vault_address(&program, &label).unwrap() };
    let net = Providers { latest: rpc, finals: vec![Rpc::new("a", rpc_url), Rpc::new("b", rpc_url)], also: vec![] };
    (Engine::new(w, payer.clone(), net, opt).expect("engine"), vault)
}

#[test]
#[ignore]
fn transfers_and_a_pipelined_batch_execute_once() {
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let (mut e, vault) = engine(&u, &payer);
    assert_eq!(vault, e.vault);

    // a transfer of 1 SOL to a fresh address
    let to = sol::random::<32>();
    let first = Request::new(fr::Kind::Transfer { to, lamports: 1_000_000_000 });
    // the next request: a batch of two transfers and a tip, whose commitment rides with the first reveal
    let (to2, to3) = (sol::random::<32>(), sol::random::<32>());
    let batch = Request::new(fr::Kind::Batch(vec![
        fr::Kind::Transfer { to: to2, lamports: 200_000_000 },
        fr::Kind::Transfer { to: to3, lamports: 300_000_000 },
        fr::Kind::Tip { lamports: 5_000 },
    ]));

    let t = Instant::now();
    let o = e.run(&first, Some(&batch), Duration::from_secs(240));
    eprintln!("transfer: {:?} in {:.1} s, errors {:?}", o.log, t.elapsed().as_secs_f64(), o.errors);
    assert!(o.done, "the transfer did not complete");
    assert!(o.log.contains(&Step::Committed) && o.log.contains(&Step::Revealed));
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 1_000_000_000);

    let t = Instant::now();
    let o = e.run(&batch, None, Duration::from_secs(240));
    eprintln!("batch: {:?} in {:.1} s, errors {:?}", o.log, t.elapsed().as_secs_f64(), o.errors);
    assert!(o.done, "the batch did not complete");
    assert!(!o.log.contains(&Step::Committed), "the batch's commitment was already on chain from the pipelined reveal");
    assert_eq!(rpc.balance(&sol::b58(&to2)).unwrap(), 200_000_000);
    assert_eq!(rpc.balance(&sol::b58(&to3)).unwrap(), 300_000_000);

    // running a finished request again changes nothing: the program records its id, and the engine sees it
    let before = rpc.balance(&sol::b58(&to)).unwrap();
    let o = e.run(&first, None, Duration::from_secs(30));
    assert!(o.done && o.log == vec![Step::Done], "a finished request is done at once: {:?}", o.log);
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), before, "a request executes at most once");
}

/// Send a transaction and wait for its result: Ok, or the on-chain error.
fn land(rpc: &Rpc, tx: &[u8], sig: &[u8; 64]) -> Result<(), String> {
    rpc.send(tx).unwrap();
    let sig = sol::b58(sig);
    let t = Instant::now();
    loop {
        if let Some(r) = rpc.status(&sig).unwrap() { return r; }
        assert!(t.elapsed() < Duration::from_secs(30), "no status");
        std::thread::sleep(Duration::from_millis(250));
    }
}

/// Grant, pay from two devices holding only the owner key, refuse an overspend in the engine and in the program,
/// and find nothing after a revoke: the same flow for either scheme.
fn session_flow(scheme: u8) {
    use frccr_engine::SessionKey;
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let main_key: fr::Key = sol::random();
    let (mut e, _) = engine_with(&u, &payer, main_key, true);

    let o = e.grant_session(scheme, 3_000_000, 10_000, Duration::from_secs(240)).expect("grant");
    assert!(o.done, "grant did not complete: {:?} {:?}", o.log, o.errors);

    // the recipient is funded first: the runtime refuses to leave an account below the rent minimum, which is not a
    // session rule (client/test/session-model.mjs found the same)
    let to = sol::random::<32>();
    let fund = ix::transfer(&payer.verifying_key().to_bytes(), &to, 10_000_000);
    let (tx, sig) = sol::transaction(&[&payer], &[fund], &rpc.blockhash().unwrap()).unwrap();
    land(&rpc, &tx, &sig).unwrap();

    let t = Instant::now();
    let sig = e.session_pay(&to, 1_000_000).expect("session payment");
    eprintln!("scheme {scheme}: session payment {sig} confirmed in {:.2} s", t.elapsed().as_secs_f64());
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 11_000_000);

    // a second device holds only the owner key: it derives the same session key and pays
    let (other, _) = engine_with(&u, &payer, main_key, false);
    let mine = e.find_session().unwrap().expect("first device finds its session");
    let theirs = other.find_session().unwrap().expect("second device finds the same session");
    assert_eq!(mine.session.key, theirs.session.key);
    assert_eq!(theirs.session.spent, 1_000_000);
    other.session_pay(&to, 1_500_000).expect("second device pays");
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 12_500_000);

    // 500,000 lamports are left of the 3,000,000 cap: more is refused before sending, with the reason
    let err = e.session_pay(&to, 600_000).unwrap_err();
    assert!(err.contains("500000 lamports left"), "{err}");
    // and the program refuses it too, when sent past the engine's own check
    let live = e.find_session().unwrap().unwrap();
    let bh = rpc.blockhash().unwrap();
    let onchain = match &live.key {
        SessionKey::Ed25519(k) => {
            let ix = ix::session_transfer(&ix::program(), &e.vault, &k.verifying_key().to_bytes(), &to, 600_000);
            let (tx, sig) = sol::transaction(&[&payer, k], &[ix], &bh).unwrap();
            land(&rpc, &tx, &sig)
        }
        SessionKey::Falcon { sk, prepared, .. } => {
            let label = fr::label(&main_key);
            let msg = fr::falcon_session_msg(&ix::program(), &label, live.epoch, live.session.seq, &to, 600_000);
            let fsig = frccr_falcon::sign(sk, &msg, &sol::random::<32>()).unwrap();
            let ix = ix::session_transfer_falcon(&ix::program(), &e.vault, &to, 600_000, live.session.seq, prepared, &fsig).unwrap();
            let budget = sol::Budget { compute_units: Some(1_400_000), loaded_data: Some(1_000_000), ..Default::default() };
            let (tx, sig) = sol::transaction_v1(&[&payer], &[ix], &bh, &budget).unwrap();
            land(&rpc, &tx, &sig)
        }
        SessionKey::Wots { seed, tree } => {
            let label = fr::label(&main_key);
            let a = rpc.account(&sol::b58(&e.vault), "confirmed").unwrap().unwrap();
            let base = fr::guard::View(frccr_wallet::alarms::guard_region(&a.data).unwrap()).wots_base();
            let leaf = (live.session.seq - base) as u32;
            let msg = fr::guard::wots_msg(&ix::program(), &label, live.epoch, live.session.seq, &to, 600_000);
            let wsig = fr::guard::wots::sign(seed, &label, live.epoch, leaf, &msg);
            let ix = ix::session_transfer_wots(&ix::program(), &e.vault, &to, 600_000, live.session.seq, &wsig, &fr::guard::wots::path(tree, leaf)).unwrap();
            let budget = sol::Budget { compute_units: Some(1_400_000), loaded_data: Some(1_000_000), ..Default::default() };
            let (tx, sig) = sol::transaction_v1(&[&payer], &[ix], &bh, &budget).unwrap();
            land(&rpc, &tx, &sig)
        }
    };
    let e2 = onchain.expect_err("the program must refuse a payment over the cap");
    assert!(e2.contains("6021"), "SessionCap is error 6021: {e2}");
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 12_500_000);

    // revocation through the hash-only key ends it
    let o = e.run(&Request::new(fr::Kind::SessionRevoke), None, Duration::from_secs(240));
    assert!(o.done, "revoke did not complete");
    assert!(e.find_session().unwrap().is_none(), "no live session after a revoke");
    assert!(e.session_pay(&to, 1).is_err());
}

#[test]
#[ignore]
fn an_ed25519_session_pays_in_one_transaction_from_any_device_within_its_cap() { session_flow(frccr_engine::SCHEME_ED25519); }

#[test]
#[ignore]
fn a_falcon_session_pays_in_one_transaction_from_any_device_within_its_cap() { session_flow(frccr_engine::SCHEME_FALCON512); }

#[test]
#[ignore]
fn a_hash_only_session_pays_in_one_transaction_from_any_device_within_its_cap() { session_flow(frccr_engine::SCHEME_WOTS); }

/// An engine on an existing account, for any key and track.
fn engine_for(rpc_url: &str, payer: &SigningKey, key: fr::Key, label: [u8; 32], track: u8, p: fr::Params) -> Engine {
    let w = Wallet::new(key, label, track, p, ix::program());
    let net = Providers { latest: Rpc::new("local", rpc_url), finals: vec![Rpc::new("a", rpc_url), Rpc::new("b", rpc_url)], also: vec![] };
    Engine::new(w, payer.clone(), net, Options::default()).expect("engine")
}

#[test]
#[ignore]
fn rotation_moves_the_account_to_new_keys_and_retires_the_old_ones() {
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let old_main: fr::Key = sol::random();
    let (mut e, _) = engine_with(&u, &payer, old_main, true);
    let before = e.status().unwrap();
    assert_eq!((before.mode, before.epoch, before.needs_migration), (0, 0, false));
    assert_eq!(e.migrate().unwrap(), None, "a current account is not migrated");

    let (new_main, new_rec): (fr::Key, fr::Key) = (sol::random(), sol::random());
    let o = e.rotate(new_main, new_rec, Duration::from_secs(240)).unwrap();
    assert!(o.done, "rotation did not complete: {:?} {:?}", o.log, o.errors);
    assert_eq!(e.status().unwrap().epoch, 1);

    // the engine now works with the new key
    let to = sol::random::<32>();
    let o = e.run(&Request::new(fr::Kind::Transfer { to, lamports: 1_000_000_000 }), None, Duration::from_secs(240));
    assert!(o.done, "the new key did not move funds: {:?}", o.errors);
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 1_000_000_000);

    // the old key opens nothing: its credentials are for epoch 0, which is gone
    let mut old = engine_for(&u, &payer, old_main, fr::label(&old_main), fr::TRACK_MAIN, params());
    let to2 = sol::random::<32>();
    let o = old.run(&Request::new(fr::Kind::Transfer { to: to2, lamports: 1_000_000 }), None, Duration::from_secs(30));
    assert!(!o.done);
    assert_eq!(rpc.balance(&sol::b58(&to2)).unwrap(), 0);
}

#[test]
#[ignore]
fn an_exhausted_account_recovers_and_recovery_can_only_rotate() {
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let attacker = funded(&rpc, 5);
    // two attempts per cell, so two burned attempts exhaust the main track
    let p = fr::Params { a_log2: 1, ..params() };
    let (main_key, rec_key): (fr::Key, fr::Key) = (sol::random(), sol::random());
    let label = fr::label(&main_key);
    let mut w = Wallet::new(main_key, label, fr::TRACK_MAIN, p, ix::program());
    let mut r = Wallet::new(rec_key, label, fr::TRACK_RECOVERY, p, ix::program());
    let vault = enroll(&mut w, &mut r, &payer, &rpc, 5_000_000_000).unwrap();
    let main = engine_for(&u, &payer, main_key, label, fr::TRACK_MAIN, p);

    // the attacker opens each attempt with a commitment it can never reveal, and lets it die
    for j in 0..2u32 {
        let ixc = ix::commit(&ix::program(), &vault, &attacker.verifying_key().to_bytes(), fr::TRACK_MAIN, 0, j, &sol::random());
        let (tx, sig) = sol::transaction(&[&attacker], &[ixc], &rpc.blockhash().unwrap()).unwrap();
        land(&rpc, &tx, &sig).unwrap();
        let t = Instant::now();
        loop {
            let a = rpc.account(&sol::b58(&vault), "confirmed").unwrap().unwrap();
            let pr = frccr_wallet::project(&frccr_wallet::decode_vault(&a.data).unwrap(), rpc.slot("processed").unwrap());
            if pr.v.main.j > j || pr.v.mode != 0 { break; }
            assert!(t.elapsed() < Duration::from_secs(120), "attempt {j} never died");
            std::thread::sleep(Duration::from_millis(500));
        }
    }
    let (tx, sig) = sol::transaction(&[&attacker], &[ix::poke(&ix::program(), &vault)], &rpc.blockhash().unwrap()).unwrap();
    land(&rpc, &tx, &sig).unwrap();
    assert_eq!(main.status().unwrap().mode, frccr_wallet::MODE_RECOVERY, "exhaustion moves the account to recovery");

    // the recovery key cannot move funds. The engine refuses before committing, so no attempt is spent on it; the
    // program's own refusal (RecoveryOnlyRotates) is client/test/e2e.mjs S9.
    let mut rec = engine_for(&u, &payer, rec_key, label, fr::TRACK_RECOVERY, p);
    let to = sol::random::<32>();
    let o = rec.run(&Request::new(fr::Kind::Transfer { to, lamports: 1_000_000 }), None, Duration::from_secs(90));
    assert!(!o.done && o.log.is_empty(), "nothing was sent: {:?}", o.log);
    assert!(o.errors.iter().any(|e| e.contains("only rotate")), "{:?}", o.errors);
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 0);

    // the main key cannot rotate an account on its recovery track; the recovery key can
    let mut main = main;
    assert!(main.rotate(sol::random(), sol::random(), Duration::from_secs(5)).unwrap_err().contains("recovery key"));
    let (new_main, new_rec): (fr::Key, fr::Key) = (sol::random(), sol::random());
    let o = rec.rotate(new_main, new_rec, Duration::from_secs(240)).unwrap();
    assert!(o.done, "recovery rotation did not complete: {:?} {:?}", o.log, o.errors);
    let st = rec.status().unwrap();
    assert_eq!((st.mode, st.epoch), (frccr_wallet::MODE_MAIN, 1));

    // the same engine now holds the new main key and moves funds
    let o = rec.run(&Request::new(fr::Kind::Transfer { to, lamports: 2_000_000 }), None, Duration::from_secs(240));
    assert!(o.done, "the new main key did not move funds: {:?}", o.errors);
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 2_000_000);
}

/// A lost everyday key: the recovery key starts a claim, the everyday key (if it still exists) cancels it by acting,
/// a second claim cannot start while one is pending nor finish early, and after the wait anyone finishes it, the
/// account is on its recovery track, and the recovery key sets new keys that move funds. Local wait: 30 slots.
#[test]
#[ignore]
fn a_lost_everyday_key_is_recovered_after_the_wait_and_the_everyday_key_can_cancel() {
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let p = params();
    let (main_key, rec_key): (fr::Key, fr::Key) = (sol::random(), sol::random());
    let label = fr::label(&main_key);
    let mut w = Wallet::new(main_key, label, fr::TRACK_MAIN, p, ix::program());
    let mut r = Wallet::new(rec_key, label, fr::TRACK_RECOVERY, p, ix::program());
    let vault = enroll(&mut w, &mut r, &payer, &rpc, 5_000_000_000).unwrap();
    let mut main = engine_for(&u, &payer, main_key, label, fr::TRACK_MAIN, p);
    let mut rec = engine_for(&u, &payer, rec_key, label, fr::TRACK_RECOVERY, p);
    assert_eq!(main.status().unwrap().claim_due, None);

    // the everyday key cannot start a claim; the recovery key can, once
    assert!(main.start_claim().is_err());
    rec.start_claim().expect("claim");
    let due = main.status().unwrap().claim_due.expect("a claim is pending");
    assert!(rec.start_claim().is_err(), "one claim at a time");

    // the everyday key cancels it by acting
    let o = main.cancel_claim(Duration::from_secs(240)).unwrap();
    assert!(o.done, "cancel did not complete: {:?}", o.errors);
    assert_eq!(main.status().unwrap().claim_due, None, "an executed main-track action cancels the claim");
    let finish = |e: &Engine| e.finish_claim();
    assert!(finish(&rec).is_err(), "nothing to finish after a cancel");

    // a new claim (the next recovery attempt), refused early, accepted after the wait
    rec.start_claim().expect("second claim");
    let due2 = rec.status().unwrap().claim_due.expect("pending");
    assert!(due2 > due);
    assert!(finish(&rec).is_err(), "the wait is not over");
    let t = Instant::now();
    while rpc.slot("processed").unwrap() < due2 + 1 {
        assert!(t.elapsed() < Duration::from_secs(120));
        std::thread::sleep(Duration::from_millis(500));
    }
    finish(&rec).expect("finish after the wait");
    let st = rec.status().unwrap();
    assert_eq!((st.mode, st.claim_due), (frccr_wallet::MODE_RECOVERY, None));

    // the recovery key sets new keys; the new everyday key moves funds
    let o = rec.rotate(sol::random(), sol::random(), Duration::from_secs(240)).unwrap();
    assert!(o.done, "rotation did not complete: {:?} {:?}", o.log, o.errors);
    assert_eq!(rec.status().unwrap().mode, frccr_wallet::MODE_MAIN);
    let to = sol::random::<32>();
    let o = rec.run(&Request::new(fr::Kind::Transfer { to, lamports: 3_000_000 }), None, Duration::from_secs(240));
    assert!(o.done, "{:?}", o.errors);
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap(), 3_000_000);
    let _ = vault;
}

/// The compiled program against fn-dsa, on the same inputs: one Falcon session, then 2,000 payments, valid and
/// corrupted in five ways, each simulated on the validator running the built program (PROGRAM_SO picks the Anchor or
/// the Pinocchio build). The program must accept exactly the payments fn-dsa-vrfy accepts for the original public
/// key and the message of the fields actually sent, and refuse the others with BadSessionSignature (6023). This
/// covers what the host tests cannot: the compiler, the sBPF target and the runtime.
#[test]
#[ignore]
fn z_the_built_program_judges_falcon_payments_as_fn_dsa_does() {
    use frccr_engine::SessionKey;
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let main_key: fr::Key = sol::random();
    let (mut e, _) = engine_with(&u, &payer, main_key, true);
    let o = e.grant_session(frccr_engine::SCHEME_FALCON512, 1_000_000_000, 100_000, Duration::from_secs(240)).expect("grant");
    assert!(o.done, "grant did not complete: {:?}", o.log);
    let to = sol::random::<32>();
    let fund = ix::transfer(&payer.verifying_key().to_bytes(), &to, 10_000_000);
    let (tx, sig) = sol::transaction(&[&payer], &[fund], &rpc.blockhash().unwrap()).unwrap();
    land(&rpc, &tx, &sig).unwrap();
    let live = e.find_session().unwrap().expect("the session is live");
    let SessionKey::Falcon { sk, pk, prepared } = &live.key else { panic!("not a Falcon session") };
    let label = fr::label(&main_key);
    let seq = live.session.seq;
    let msg = |lamports: u64| fr::falcon_session_msg(&ix::program(), &label, live.epoch, seq, &to, lamports);
    let budget = sol::Budget { compute_units: Some(300_000), loaded_data: Some(1_000_000), ..Default::default() };
    let bh = rpc.blockhash().unwrap();
    let mut r = u64::from_le_bytes(sol::random::<8>());
    let mut next = move || { r ^= r << 13; r ^= r >> 7; r ^= r << 17; r };
    let (mut agree, mut accepted, mut units) = (0u32, 0u32, Vec::new());
    for case in 0..2000u32 {
        let signed: u64 = 1 + next() % 1000;
        let mut s = frccr_falcon::sign(sk, &msg(signed), &sol::random::<32>()).unwrap();
        let mut sent = signed;
        match case % 6 {
            0 => {}                                                            // valid
            1 => { let b = 41 + (next() as usize) % (s.len() - 41); s[b] ^= 1 << (next() % 8); } // one bit of s2
            2 => { let b = 1 + (next() as usize) % 40; s[b] ^= 1 << (next() % 8); }              // one bit of the nonce
            3 => { for v in &mut s[41..] { *v = next() as u8; } }              // random s2 bytes
            4 => { sent = signed + 1; }                                        // a relayer changes the amount
            _ => { let b = 41 + (next() as usize) % (s.len() - 41); s[b] = 0; } // a zeroed byte
        }
        let want = frccr_falcon::verify(pk, &s, &msg(sent));
        let ixn = ix::session_transfer_falcon(&ix::program(), &e.vault, &to, sent, seq, prepared, &s).unwrap();
        let (tx, _) = sol::transaction_v1(&[&payer], &[ixn], &bh, &budget).unwrap();
        let got = rpc.simulate(&tx).unwrap();
        match &got {
            Ok(n) => units.push(*n),
            Err(err) => assert!(err.contains("6023"), "case {case}: refused for another reason: {err}"),
        }
        assert_eq!(got.is_ok(), want, "case {case} (kind {}): the program says {:?}, fn-dsa says {want}", case % 6, got);
        agree += 1;
        accepted += u32::from(want);
    }
    units.sort_unstable();
    eprintln!("{agree} payments judged as fn-dsa judges them, {accepted} accepted; compute {}..{} units",
              units.first().unwrap_or(&0), units.last().unwrap_or(&0));
    assert!((300..2000).contains(&accepted), "both verdicts must occur: {accepted} accepted");
}

/// Wait until the validator's slot reaches `slot`.
fn until_slot(rpc: &Rpc, slot: u64) {
    let t = Instant::now();
    while rpc.slot("processed").unwrap_or(0) < slot {
        assert!(t.elapsed() < Duration::from_secs(300), "slot {slot} did not arrive");
        std::thread::sleep(Duration::from_millis(400));
    }
}

#[test]
#[ignore]
fn protection_limit_guardian_and_heir_from_the_engine() {
    use frccr_wallet::codes::{Code, Role};
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    let (mut e, vault) = engine(&u, &payer);
    let t = Duration::from_secs(240);
    let hold = 200; // longer than the engine's own wait for finality, so the early attempt is really early

    // a limit from nothing executes at once
    let out = e.run(&Request::new(fr::Kind::SetPolicy { cap: 100_000_000, window: 10_000, hold, d0: 0, allow: vec![], off: false }), None, t);
    assert!(out.done, "{:?}", out.errors);
    let g = e.guard_info().unwrap().expect("a guard region");
    assert!(g.active && g.held_mature.is_none());
    assert_eq!((g.cap, g.hold), (100_000_000, hold));

    // naming a guardian loosens nothing a thief needs, but it is never immediate: it is held, then executed
    let code = Code::new(Role::Guardian(0), vault, sol::random());
    let out = e.run(&Request::new(fr::Kind::SetGuardians { tips: [code.tip(), [0; 48]], deposit: 10_000_000 }), None, t);
    assert!(out.done, "{:?}", out.errors);
    let mature = e.guard_info().unwrap().unwrap().held_mature.expect("held");
    let (bytes, kind) = e.held_action(60).unwrap().expect("found in the history");
    assert!(matches!(kind, fr::Kind::SetGuardians { .. }) && !bytes.is_empty());
    assert!(e.execute_held().is_err(), "refused before the hold is over");
    until_slot(&rpc, mature);
    e.execute_held().expect("executes after the hold");
    let g = e.guard_info().unwrap().unwrap();
    assert_eq!(g.guardians[0], Some(code.tip()));
    assert!(g.held_mature.is_none());

    // a payment over the limit waits, and the guardian's code stops it, paying the account the deposit
    let to = sol::random::<32>();
    let out = e.run(&Request::new(fr::Kind::Transfer { to, lamports: 500_000_000 }), None, t);
    assert!(out.done, "{:?}", out.errors);
    assert!(e.guard_info().unwrap().unwrap().held_mature.is_some(), "over the limit, so held");
    let before = rpc.balance(&sol::b58(&vault)).unwrap();
    let parsed = Code::decode(&code.encode()).unwrap();
    e.use_code(&parsed).expect("the guardian stops it");
    assert!(e.guard_info().unwrap().unwrap().held_mature.is_none(), "the veto cleared it");
    assert_eq!(rpc.balance(&sol::b58(&vault)).unwrap(), before + 10_000_000, "the deposit went to the account");
    assert_eq!(rpc.balance(&sol::b58(&to)).unwrap_or(0), 0, "nothing was paid");

    // an heir: named (held, then executed), then the heir's code starts a claim
    let heir_code = Code::new(Role::Heir, vault, sol::random());
    let heir = sol::random::<32>();
    let out = e.run(&Request::new(fr::Kind::SetHeir { to: heir, tip: heir_code.tip(), wait: 40 }), None, t);
    assert!(out.done, "{:?}", out.errors);
    until_slot(&rpc, e.guard_info().unwrap().unwrap().held_mature.expect("held"));
    e.execute_held().expect("the heir is named");
    e.use_code(&Code::decode(&heir_code.encode()).unwrap()).expect("the claim starts");
    let g = e.guard_info().unwrap().unwrap();
    let (to, _, wait, due) = g.heir.expect("an heir");
    assert_eq!((to, wait), (heir, 40));
    assert!(due.is_some(), "a claim is pending");
    println!("protection: limit, guardian veto (deposit paid) and heir claim all ran through the engine");
}

#[test]
#[ignore]
fn a_token_is_listed_and_sent_from_the_account() {
    use frccr_engine::sol::{Ix, Meta};
    use frccr_engine::tokens;
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    // as a wallet that pays its fee payer back runs it: the tip sits inside the bound send
    let (mut e, vault) = engine_opts(&u, &payer, sol::random(), true, Options { reimburse: true, ..Options::default() });
    let token = sol::pubkey(tokens::TOKEN).unwrap();
    let me = payer.verifying_key().to_bytes();

    // a mint with 6 decimals, 25 tokens minted to the account's associated token account
    let mint_key = SigningKey::from_bytes(&sol::random());
    let mint = mint_key.verifying_key().to_bytes();
    let mut create = vec![0u8, 0, 0, 0];
    create.extend_from_slice(&1_461_600u64.to_le_bytes());
    create.extend_from_slice(&82u64.to_le_bytes());
    create.extend_from_slice(&token);
    let mut init = vec![20u8, 6];
    init.extend_from_slice(&me);
    init.push(0);
    let vault_ata = tokens::ata(&vault, &mint, &token).unwrap();
    let mut mint_to = vec![7u8];
    mint_to.extend_from_slice(&25_000_000u64.to_le_bytes());
    let ixs = vec![
        Ix { program: [0; 32], accounts: vec![Meta::ws(me), Meta::ws(mint)], data: create },
        Ix { program: token, accounts: vec![Meta::w(mint)], data: init },
        tokens::create_ata(&me, &vault, &mint, &token).unwrap(),
        Ix { program: token, accounts: vec![Meta::w(mint), Meta::w(vault_ata), Meta { key: me, signer: true, writable: false }], data: mint_to },
    ];
    let (tx, sig) = sol::transaction(&[&payer, &mint_key], &ixs, &rpc.blockhash().unwrap()).unwrap();
    rpc.send(&tx).unwrap();
    let t0 = Instant::now();
    loop {
        match rpc.status(&sol::b58(&sig)).unwrap() {
            Some(r) => { r.expect("mint setup"); break; }
            None => { assert!(t0.elapsed() < Duration::from_secs(60), "mint setup did not land"); std::thread::sleep(Duration::from_millis(400)); }
        }
    }
    // the engine reads holdings at "confirmed"; wait for the mint to reach it
    let mut held = e.tokens().unwrap();
    while held.is_empty() && t0.elapsed() < Duration::from_secs(60) { std::thread::sleep(Duration::from_millis(400)); held = e.tokens().unwrap(); }
    assert_eq!(held.len(), 1);
    assert_eq!((held[0].mint, held[0].amount, held[0].decimals), (mint, 25_000_000, 6));

    // send 7.5 to a wallet that has no token account yet
    let friend = sol::random::<32>();
    let out = e.send_token(&held[0], &friend, 7_500_000, Duration::from_secs(240)).unwrap();
    assert!(out.done, "{:?}", out.errors);
    let left = e.tokens().unwrap();
    assert_eq!(left[0].amount, 17_500_000);
    std::thread::sleep(Duration::from_secs(2));
    let theirs = tokens::parse_holdings(&rpc.token_accounts(&sol::b58(&friend), tokens::TOKEN).unwrap(), &token);
    assert_eq!(theirs.len(), 1);
    assert_eq!(theirs[0].amount, 7_500_000);
    println!("tokens: listed 25, sent 7.5, 17.5 left, the friend holds 7.5");
}

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn unhex(s: &str) -> Vec<u8> { (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect() }

/// A swap on a mainnet fork, step 1 (needs the network, not a validator): makes the account's everyday key, asks
/// Jupiter for a live direct Whirlpool route of 0.1 SOL to USDC for that account, and writes key, account, quote and
/// route to SWAP_FILE. scripts/swap-fork.sh then starts a validator that clones the route's accounts from mainnet.
#[test]
#[ignore]
fn swap_fork_prepare() {
    use frccr_engine::swap;
    let file = std::env::var("SWAP_FILE").expect("SWAP_FILE");
    let main_key: fr::Key = sol::random();
    let vault = ix::vault_address(&ix::program(), &fr::label(&main_key)).unwrap();
    let url = format!("{}/quote?inputMint={}&outputMint=EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v&amount=100000000&slippageBps=100&onlyDirectRoutes=true&dexes=Whirlpool",
                      swap::API, swap::WSOL);
    let raw: serde_json::Value = serde_json::from_slice(&swap::direct(&url, None).unwrap()).unwrap();
    let q = swap::parse_quote(raw.clone()).unwrap();
    let route = swap::route(&swap::direct, &q, &vault).unwrap();
    let out = serde_json::json!({ "key": hex(&main_key), "vault": sol::b58(&vault), "quote": raw, "instructions": route });
    std::fs::write(&file, serde_json::to_vec_pretty(&out).unwrap()).unwrap();
    println!("route for {} written: {} -> at least {} (expected {})", sol::b58(&vault), q.amount_in, q.out_min, q.out_expected);
}

/// A swap on a mainnet fork, step 2: on a validator holding Jupiter, Whirlpool and the route's pool accounts cloned
/// from mainnet, the account registers, the fee payer opens its token accounts, and the engine swaps 0.1 SOL to USDC
/// (a wrap, then the swap as one bound action), paying its fee payer back. The account must end with at least the quote less slippage.
#[test]
#[ignore]
fn a_swap_through_jupiter_on_a_mainnet_fork() {
    use frccr_engine::{swap, tokens};
    let f: serde_json::Value = serde_json::from_slice(&std::fs::read(std::env::var("SWAP_FILE").expect("SWAP_FILE")).unwrap()).unwrap();
    let main_key: fr::Key = unhex(f["key"].as_str().unwrap()).try_into().unwrap();
    let u = url();
    let rpc = Rpc::new("local", &u);
    let payer = funded(&rpc, 20);
    // the fee payer is paid back inside each action, as a wallet would
    let (mut e, vault) = engine_opts(&u, &payer, main_key, true, Options { reimburse: true, ..Options::default() });
    assert_eq!(sol::b58(&vault), f["vault"].as_str().unwrap());
    let q = swap::parse_quote(f["quote"].clone()).unwrap();
    let saved = serde_json::to_vec(&f["instructions"]).unwrap();
    let fetch = move |_: &str, _: Option<&[u8]>| -> Result<Vec<u8>, String> { Ok(saved.clone()) };
    let before = rpc.balance(&sol::b58(&vault)).unwrap();
    let t0 = Instant::now();
    let out = e.swap(&fetch, &q, Duration::from_secs(240)).unwrap();
    assert!(out.done, "{:?}", out.errors);
    let token = sol::pubkey(tokens::TOKEN).unwrap();
    let mut usdc = 0;
    while usdc == 0 && t0.elapsed() < Duration::from_secs(300) {
        usdc = tokens::parse_holdings(&rpc.token_accounts(&sol::b58(&vault), tokens::TOKEN).unwrap(), &token)
            .iter().filter(|h| h.mint == q.output).map(|h| h.amount).sum();
        std::thread::sleep(Duration::from_millis(400));
    }
    let after = rpc.balance(&sol::b58(&vault)).unwrap();
    assert!(usdc >= q.out_min, "received {usdc}, the quote promised at least {}", q.out_min);
    println!("swap: {:.4} SOL out of the account, {:.6} USDC in (quote {:.6}, floor {:.6}), {:.1} s",
             (before - after) as f64 / 1e9, usdc as f64 / 1e6, q.out_expected as f64 / 1e6, q.out_min as f64 / 1e6, t0.elapsed().as_secs_f64());
}
