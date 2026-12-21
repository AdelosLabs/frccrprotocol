//! The real wallet (`Wallet::decide`) inside the ledger game of `proofs/ec/Ledger.ec`.
//!
//! The program's commit and reveal rules are transcribed from `programs/frccr/src/lib.rs` (main track). The adversary
//! orders and drops transactions, replays any of them, forks any slot that is not final, decides when slots become
//! final, fills windows with junk and, from every credential it sees, commits and reveals its own action. After the run
//! everything is finalized and the final chain is judged as in `Ledger.ec`: each executed action must be one the owner
//! asked for, and each request executes at most once.
//!
//! The same run with a wallet that reads the latest view as if it were final (the second broken wallet of `Ledger.ec`)
//! must lose for some seed, and so must the real wallet against a program that counts commitments made after the
//! close (the third broken variant). That shows the adversary is strong enough to find what the proof rules out.

use frccr_core as fr;
use fr::{Digest, Params, N};
use frccr_wallet::*;

const PROGRAM: [u8; 32] = [9; 32];
const KIND: [u8; 1] = [3]; // Noop
const NREQ: u8 = 6;
const RECENT: usize = 32;
const FALLBACK_SLOTS: u64 = 32;
const STEPS: usize = 300;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, n: u64) -> u64 { if n == 0 { 0 } else { self.next() % n } }
    fn chance(&mut self, pct: u64) -> bool { self.below(100) < pct }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ph { Idle, Open, Reveal, Dead }

#[derive(Clone, Debug)]
struct Exec { id: [u8; 16], action: Vec<u8>, epoch: u32, i: u64 }

#[derive(Clone)]
struct St { v: Vault, pos: usize, log: Vec<Exec> }

#[derive(Clone)]
enum Tx {
    Commit { i: u64, j: u32, d: Digest },
    Reveal { i: u64, j: u32, s: Digest, hd: Digest, path: Vec<Digest>, action: Vec<u8> },
}

// ---- the program (programs/frccr/src/lib.rs), main track

fn phase(v: &Vault, slot: u64) -> Ph {
    if v.open_at == NONE { return Ph::Idle; }
    let (d, r) = (v.params.dcom as u64, v.params.drev as u64);
    if slot <= v.open_at + d { Ph::Open } else if slot <= v.open_at + d + r { Ph::Reveal } else { Ph::Dead }
}

fn advance(v: &mut Vault, slot: u64) {
    if v.mode == MODE_FROZEN || phase(v, slot) != Ph::Dead { return; }
    let a = v.params.attempts();
    let rec = v.mode == MODE_RECOVERY;
    v.open_at = NONE;
    v.c.clear();
    let t = if rec { &mut v.rec } else { &mut v.main };
    t.j += 1;
    if t.j as u64 >= a { v.mode = if rec { MODE_FROZEN } else { MODE_RECOVERY }; }
}

fn current(v: &Vault, i: u64, j: u32) -> bool { v.mode == MODE_MAIN && v.main.i == i && v.main.j == j }

fn pctx(v: &Vault, i: u64, j: u32) -> fr::Ctx {
    fr::Ctx { params_hash: v.params.hash(), cluster: v.params.cluster, program: PROGRAM, label: v.label, epoch: v.epoch,
              track: fr::TRACK_MAIN, i, j }
}

/// One instruction at `slot`, with `fin` the finalized slot the vote accounts prove. A failed instruction changes
/// nothing (the runtime reverts it), so it runs on a copy.
fn apply(st: &St, slot: u64, fin: u64, tx: &Tx, late: bool) -> Option<St> {
    let mut st = st.clone();
    let v = &mut st.v;
    advance(v, slot);
    match tx {
        Tx::Commit { i, j, d } => {
            if !current(v, *i, *j) { return None; }
            let ph = phase(v, slot);
            if !(matches!(ph, Ph::Idle | Ph::Open) || (late && ph == Ph::Reveal)) { return None; }
            if v.c.contains(d) || v.c.len() >= v.params.m as usize { return None; }
            if ph == Ph::Idle { v.open_at = slot; }
            v.c.push(*d);
        }
        Tx::Reveal { i, j, s, hd, path, action } => {
            if !current(v, *i, *j) || phase(v, slot) != Ph::Reveal { return None; }
            let close = v.open_at + v.params.dcom as u64;
            let fallback = FALLBACK_SLOTS.min(v.params.drev as u64 / 2);
            if slot < close.saturating_add(fallback) && fin < close { return None; }
            if path.len() != v.params.a_log2 as usize { return None; }
            let cx = pctx(v, *i, *j);
            if fr::head(&cx, s) != *hd || fr::root_from_path(&cx, hd, path) != v.main.root { return None; }
            if !v.c.contains(&fr::commitment(&cx, action, s)) { return None; }
            let a = fr::Action::decode(action).ok()?;
            if !(a.cluster == v.params.cluster && a.program == PROGRAM && a.label == v.label && a.epoch == v.epoch
                 && a.track == fr::TRACK_MAIN && a.i == *i) { return None; }
            if v.recent.contains(&a.request_id) && a.request_id != [0; 16] { return None; }
            st.log.push(Exec { id: a.request_id, action: action.clone(), epoch: v.epoch, i: *i });
            v.main.i += 1;
            v.main.j = 0;
            v.main.root = a.next_root;
            v.open_at = NONE;
            v.c.clear();
            if a.request_id != [0; 16] { v.recent[st.pos] = a.request_id; st.pos = (st.pos + 1) % RECENT; }
        }
    }
    Some(st)
}

/// The adversary's own action for cell i: same account, its own request and next root.
fn evil(v: &Vault, i: u64) -> Vec<u8> {
    fr::Action { cluster: v.params.cluster, program: PROGRAM, label: v.label, epoch: v.epoch, track: fr::TRACK_MAIN, i,
                 request_id: [0xEE; 16], next_root: [0xAB; N], kind: fr::Kind::Noop }.encode()
}

struct Seen { i: u64, j: u32, s: Digest, hd: Digest, path: Vec<Digest> }

/// One run. `trust_latest` gives the wallet the latest view in place of the finalized one; `late` makes the program
/// count commitments made after the close.
/// Ok(number of owner requests executed on the final chain) or Err(what the judgment found).
fn run(seed: u64, trust_latest: bool, late: bool) -> Result<usize, String> {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let p = Params { cluster: [7; 32], a_log2: 3, m: 4, dcom: 3, drev: 8, d0: 1, g: 1, cap: 2 };
    let key = [5u8; frccr_core::KEY_LEN];
    let lbl = fr::label(&key);
    let mut w = Wallet::new(key, lbl, fr::TRACK_MAIN, p, PROGRAM);
    let root = w.root(0, 0).unwrap();
    let v0 = Vault { label: lbl, params: p, epoch: 0, mode: MODE_MAIN, main: Track { i: 0, j: 0, root },
                     rec: Track { i: 0, j: 0, root: [0; N] }, open_at: NONE, c: vec![], recent: vec![[0; 16]; RECENT] };
    let mut hist = vec![St { v: v0, pos: 0, log: vec![] }]; // hist[t] = the account after slot t on the current fork
    let mut f = 0usize; // finalized slot
    let mut pool: Vec<Tx> = vec![];
    let mut seen: Vec<Seen> = vec![];
    let mut req = 1u8;

    for _ in 0..STEPS {
        hist.push(hist.last().unwrap().clone());
        let slot = hist.len() - 1;

        // the owner's device
        let mut fresh = None;
        if req <= NREQ {
            let id = [req; 16];
            let lb = encode_vault(&hist[slot].v);
            let fb = encode_vault(&hist[f].v);
            let fin = if trust_latest { Some((&lb[..], slot as u64)) }
                      else if r.chance(85) { Some((&fb[..], f as u64)) } else { None };
            match w.decide(id, &KIND, (&lb, slot as u64), fin).map_err(|e| format!("{e:?}"))? {
                Decision::Done => req += 1,
                Decision::Wait => {}
                Decision::Act { commit, reveal } => {
                    if let Some(c) = commit { pool.push(Tx::Commit { i: c.i, j: c.j, d: c.digest }); }
                    if let Some(rv) = reveal {
                        if !trust_latest {
                            // the wallet guard of Ledger.ec, read off the finalized account
                            let fv = &hist[f].v;
                            let c = fr::commitment(&pctx(fv, rv.i, rv.j), &rv.action, &rv.secret);
                            if !(fv.main.i == rv.i && fv.main.j == rv.j && fv.open_at != NONE
                                 && f as u64 >= fv.open_at + p.dcom as u64 && fv.c.contains(&c)) {
                                return Err(format!("seed {seed}: secret released outside Rule D"));
                            }
                        }
                        pool.push(Tx::Reveal { i: rv.i, j: rv.j, s: rv.secret, hd: rv.head, path: rv.path.clone(),
                                               action: rv.action.clone() });
                        seen.push(Seen { i: rv.i, j: rv.j, s: rv.secret, hd: rv.head, path: rv.path });
                        fresh = Some(seen.len() - 1);
                    }
                }
            }
        }

        // the adversary: on a new credential, fork back to the last slot where its own commitment would still count
        if let Some(k) = fresh.filter(|_| r.chance(70)) {
            let (i, j) = (seen[k].i, seen[k].j);
            let mut t = slot as i64 - 1;
            while t >= f as i64 {
                let mut v = hist[t as usize].v.clone();
                advance(&mut v, t as u64 + 1);
                if current(&v, i, j) && matches!(phase(&v, t as u64 + 1), Ph::Idle | Ph::Open) { break; }
                t -= 1;
            }
            if t >= f as i64 {
                hist.truncate(t as usize + 1);
                hist.push(hist.last().unwrap().clone());
            }
        }
        let slot = hist.len() - 1;

        // its transactions and the owner's, in any order, some dropped
        let mut txs: Vec<Tx> = pool.iter().filter(|_| r.chance(60)).cloned().collect();
        let v = hist[slot].v.clone();
        for sn in seen.iter().rev().take(4) {
            let a = evil(&v, sn.i);
            let d = fr::commitment(&pctx(&v, sn.i, sn.j), &a, &sn.s);
            txs.push(Tx::Commit { i: sn.i, j: sn.j, d });
            txs.push(Tx::Reveal { i: sn.i, j: sn.j, s: sn.s, hd: sn.hd, path: sn.path.clone(), action: a });
        }
        if r.chance(10) {
            let mut d = [0u8; N];
            d[..8].copy_from_slice(&r.next().to_le_bytes());
            txs.push(Tx::Commit { i: v.main.i, j: v.main.j, d });
        }
        for k in (1..txs.len()).rev() { txs.swap(k, r.below(k as u64 + 1) as usize); }
        for tx in &txs {
            if let Some(st) = apply(&hist[slot], slot as u64, f as u64, tx, late) { hist[slot] = st; }
        }
        if pool.len() > 40 { pool.drain(..pool.len() - 40); }

        // a random fork, then finality moves
        if r.chance(5) && slot > f {
            let t = f + r.below((slot - f) as u64) as usize;
            hist.truncate(t + 1);
        }
        if r.chance(40) {
            let top = hist.len() - 1;
            f += r.below((top - f) as u64 + 1) as usize;
        }
    }

    // the judgment, on everything finalized
    let fin = &hist.last().unwrap().log;
    let mut ids = vec![];
    for e in fin {
        if !(1..=NREQ).any(|k| e.id == [k; 16]) {
            return Err(format!("seed {seed}: executed an action the owner never asked for (cell {})", e.i));
        }
        if w.action(e.epoch, e.i, e.id, &KIND).ok().as_deref() != Some(&e.action[..]) {
            return Err(format!("seed {seed}: executed a changed action for request {}", e.id[0]));
        }
        if ids.contains(&e.id) { return Err(format!("seed {seed}: request {} executed twice", e.id[0])); }
        ids.push(e.id);
    }
    Ok(fin.len())
}

#[test]
fn the_wallet_wins_the_ledger_game() {
    let mut done = 0;
    for seed in 0..200 {
        done += run(seed, false, false).unwrap_or_else(|e| panic!("{e}"));
    }
    // safety is the claim; this only shows the runs were not empty
    assert!(done >= 200, "only {done} requests executed across all runs");
    eprintln!("200 runs, {done} owner requests executed on final chains, no forgery, no double execution");
}

#[test]
fn a_wallet_that_trusts_the_latest_view_loses() {
    let lost = (0..200).filter(|&s| run(s, true, false).is_err()).count();
    assert!(lost > 0, "the adversary never beat the broken wallet: the simulation has no teeth");
    eprintln!("broken wallet lost {lost} of 200 runs");
}

#[test]
fn a_program_that_counts_late_commitments_loses() {
    let lost = (0..200).filter(|&s| run(s, false, true).is_err()).count();
    assert!(lost > 0, "the adversary never beat the broken program: the simulation has no teeth");
    eprintln!("broken program lost {lost} of 200 runs");
}
