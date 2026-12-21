//! The runs. Each account walks commit, wait, reveal (and with pipelining, reveal plus the next commit) at an offered
//! rate; a follower reads every confirmed block once, so the generator learns what landed from the chain itself, and
//! the same blocks become the report. A reveal is released only when the finalized slot has passed its commit's slot
//! plus D_com: the condition a wallet waits for (Rule D), here read from finality instead of the account.

use crate::keys::{self, Master};
use crate::net::{Rpc, Sink};
use crate::prep::{Acct, Pay, Prep};
use ed25519_dalek::SigningKey;
use frccr_core as fr;
use frccr_engine::{ix, sol::{self, Budget, Ix, Pubkey}};
use serde_json::Value;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{mpsc, Arc, RwLock};
use std::time::{Duration, Instant};

const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode { Register, Commits, Reveals, Payments, Pipelined, Packed, QuickPay }

pub struct Opts {
    pub mode: Mode,
    pub rate: f64,          // transactions (register, commits) or payments (the rest) offered per second
    pub seconds: u64,       // how long new work is offered
    pub cu_commit: u32,
    pub cu_reveal: u32,
    pub cu_quick: u32,      // quick pay: one Falcon-512 session transfer
    pub loaded: u32,        // loaded-accounts data limit, bytes
    pub pack: usize,        // commits per transaction in packed runs
    pub relayers: u32,
    pub out: String,        // directory for blocks.csv and summary.json
}

/// What the generator sent, by signature.
#[derive(Clone, Copy)]
enum Sent { Register(u32), Commit(u32), Reveal(u32, u8), PackedCommit, PackedReveal, Quick(u32, u8) }

struct Landed { sig: String, slot: u64, ok: bool, cu: u64 }

/// One block as the report needs it.
#[derive(Default, Clone)]
struct BlockRow { slot: u64, txs: u64, votes: u64, ours_ok: u64, ours_err: u64, ours_bytes: u64, cu: u64, payments: u64 }

fn b58(s: &[u8; 64]) -> String { bs58::encode(s).into_string() }

fn cu_limit(units: u32) -> Ix {
    let mut data = vec![2u8];
    data.extend_from_slice(&units.to_le_bytes());
    Ix { program: frccr_engine::sol::pubkey(COMPUTE_BUDGET).unwrap_or([0; 32]), accounts: vec![], data }
}

fn loaded_limit(bytes: u32) -> Ix {
    let mut data = vec![4u8];
    data.extend_from_slice(&bytes.to_le_bytes());
    Ix { program: frccr_engine::sol::pubkey(COMPUTE_BUDGET).unwrap_or([0; 32]), accounts: vec![], data }
}

/// Legacy when it fits (with explicit compute and loaded-data limits, so the scheduler reserves what is used, not
/// the 200,000-unit default), otherwise version 1 with the same limits in its config.
fn sign(signers: &[&SigningKey], mut ixs: Vec<Ix>, bh: &[u8; 32], cu: u32, loaded: u32) -> Result<(Vec<u8>, [u8; 64]), String> {
    let mut legacy = vec![cu_limit(cu), loaded_limit(loaded)];
    legacy.extend(ixs.iter().cloned());
    match sol::transaction(signers, &legacy, bh) {
        Ok(t) => Ok(t),
        Err(_) => {
            let budget = Budget { priority_fee_lamports: None, compute_units: Some(cu), loaded_data: Some(loaded), heap: None };
            sol::transaction_v1(signers, &std::mem::take(&mut ixs), bh, &budget)
        }
    }
}

struct Env<'a> {
    prep: &'a Prep,
    sink: &'a dyn Sink,
    bh: Arc<RwLock<[u8; 32]>>,
    payers: Vec<SigningKey>,
    o: &'a Opts,
}

impl Env<'_> {
    fn blockhash(&self) -> [u8; 32] { self.bh.read().map(|g| *g).unwrap_or([0; 32]) }
    fn acct(&self, i: u32) -> Result<&Acct, String> { self.prep.accts.get(i as usize).ok_or_else(|| format!("no account {i}")) }
    fn payer(&self, i: u32) -> Result<&SigningKey, String> { self.payers.get(i as usize).ok_or_else(|| format!("no payer {i}")) }

    fn register_tx(&self, i: u32) -> Result<(Vec<u8>, [u8; 64]), String> {
        let a = self.acct(i)?;
        let payer = self.payer(i)?;
        let pk = payer.verifying_key().to_bytes();
        let quick = a.quick.as_ref().map_or(0, |q| q.to.len() as u64);
        let fund: u64 = a.pays.iter().map(|p| crate::prep::AMOUNT.saturating_mul(p.to.len() as u64)).sum::<u64>()
            .saturating_add(crate::prep::AMOUNT.saturating_mul(quick)).saturating_add(10_000_000);
        let ixs = vec![ix::register(&self.prep.program, &a.vault, &pk, &a.label, &self.prep.params, &a.main_root, &a.rec_root),
                       ix::transfer(&pk, &a.vault, fund)];
        sign(&[payer], ixs, &self.blockhash(), 60_000, self.o.loaded)
    }

    fn commit_ix(&self, i: u32, p: usize, payer: &Pubkey) -> Result<Ix, String> {
        let a = self.acct(i)?;
        let q = a.pays.get(p).ok_or("no such payment")?;
        Ok(ix::commit(&self.prep.program, &a.vault, payer, fr::TRACK_MAIN, p as u64, 0, &q.c))
    }

    fn reveal_ix(&self, i: u32, p: usize, payer: &Pubkey) -> Result<Ix, String> {
        let a = self.acct(i)?;
        let q: &Pay = a.pays.get(p).ok_or("no such payment")?;
        let kind = q.kind();
        ix::reveal(&self.prep.program, &a.vault, fr::TRACK_MAIN, p as u64, 0, &q.s, &q.hd, &q.path, &q.tau,
                   &ix::remaining(&kind, payer), &[])
    }

    /// Quick pay transfer `k` of account `i`: the pre-signed Falcon signature over counter k, in one transaction
    /// the account's payer sends (version 1: about 2 KB).
    fn quick_tx(&self, i: u32, k: usize) -> Result<(Vec<u8>, [u8; 64]), String> {
        let a = self.acct(i)?;
        let q = a.quick.as_ref().ok_or("this preparation has no quick pay (prepare with --falcon)")?;
        let (sig, to) = (q.sigs.get(k).ok_or("no such transfer")?, q.to.get(k).ok_or("no such transfer")?);
        let ixx = ix::session_transfer_falcon(&self.prep.program, &a.vault, to, crate::prep::AMOUNT, k as u64, &q.prepared, sig)?;
        sign(&[self.payer(i)?], vec![ixx], &self.blockhash(), self.o.cu_quick, self.o.loaded)
    }

    fn commit_tx(&self, i: u32) -> Result<(Vec<u8>, [u8; 64]), String> {
        let payer = self.payer(i)?;
        let ixs = vec![self.commit_ix(i, 0, &payer.verifying_key().to_bytes())?];
        sign(&[payer], ixs, &self.blockhash(), self.o.cu_commit, self.o.loaded)
    }

    /// The reveal of payment `p`, carrying payment `p + 1`'s commit when pipelining and there is one.
    fn reveal_tx(&self, i: u32, p: usize, pipelined: bool) -> Result<(Vec<u8>, [u8; 64]), String> {
        let payer = self.payer(i)?;
        let pk = payer.verifying_key().to_bytes();
        let mut ixs = vec![self.reveal_ix(i, p, &pk)?];
        let mut cu = self.o.cu_reveal;
        if pipelined && p + 1 < self.acct(i)?.pays.len() {
            ixs.push(self.commit_ix(i, p + 1, &pk)?);
            cu = cu.saturating_add(self.o.cu_commit);
        }
        sign(&[payer], ixs, &self.blockhash(), cu, self.o.loaded)
    }

    fn send(&self, built: Result<(Vec<u8>, [u8; 64]), String>, what: Sent, sent: &mut HashMap<String, (Sent, usize)>) -> Result<String, String> {
        let (wire, sig) = built?;
        let s = b58(&sig);
        sent.insert(s.clone(), (what, wire.len()));
        self.sink.submit(wire);
        Ok(s)
    }
}

/// Reads every confirmed block from `from` on, until `stop`; sends what landed and keeps one row per block.
fn follow(rpc: Rpc, from: u64, stop: Arc<AtomicBool>, tx: mpsc::Sender<Landed>, rows: mpsc::Sender<(BlockRow, Vec<(String, bool)>)>) {
    let mut next = from;
    while !stop.load(Ordering::Relaxed) {
        let tip = match rpc.slot("confirmed") { Ok(t) => t, Err(_) => { std::thread::sleep(Duration::from_millis(200)); continue } };
        if tip < next { std::thread::sleep(Duration::from_millis(100)); continue; }
        let Ok(have) = rpc.blocks(next, tip) else { std::thread::sleep(Duration::from_millis(200)); continue };
        for slot in have {
            let Ok(b) = rpc.block(slot) else { continue };
            let mut row = BlockRow { slot, ..BlockRow::default() };
            let mut sigs = Vec::new();
            for t in b.get("transactions").and_then(Value::as_array).into_iter().flatten() {
                row.txs = row.txs.saturating_add(1);
                let cu = t.pointer("/meta/computeUnitsConsumed").and_then(Value::as_u64).unwrap_or(0);
                row.cu = row.cu.saturating_add(cu);
                let keys = t.pointer("/transaction/message/accountKeys").and_then(Value::as_array);
                if keys.is_some_and(|k| k.iter().any(|x| x.as_str() == Some("Vote111111111111111111111111111111111111111"))) {
                    row.votes = row.votes.saturating_add(1);
                    continue;
                }
                let ok = t.pointer("/meta/err").is_none_or(Value::is_null);
                if let Some(sig) = t.pointer("/transaction/signatures/0").and_then(Value::as_str) {
                    sigs.push((sig.to_string(), ok));
                    let _ = tx.send(Landed { sig: sig.to_string(), slot, ok, cu });
                }
            }
            let _ = rows.send((row, sigs));
        }
        next = tip.saturating_add(1);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ph { Todo, CommitSent, Committed(u64), RevealSent, Done, Failed }

pub fn run(prep: &Prep, m: &Master, rpc_url: &str, sink: &dyn Sink, o: &Opts) -> Result<(), String> {
    let rpc = Rpc::new(rpc_url);
    let n = u32::try_from(prep.accts.len()).map_err(|_| "too many accounts")?;
    eprintln!("deriving {n} payer keys");
    let payers: Vec<SigningKey> = (0..n).map(|i| keys::payer(m, i)).collect();
    let bh = Arc::new(RwLock::new(rpc.blockhash()?));
    let stop = Arc::new(AtomicBool::new(false));
    let bh_thread = {
        let (bh, stop, rpc) = (Arc::clone(&bh), Arc::clone(&stop), rpc.clone());
        std::thread::spawn(move || while !stop.load(Ordering::Relaxed) {
            if let Ok(h) = rpc.blockhash() { if let Ok(mut g) = bh.write() { *g = h; } }
            std::thread::sleep(Duration::from_secs(2));
        })
    };
    let finalized = Arc::new(AtomicU64::new(rpc.slot("finalized")?));
    let fin_thread = {
        let (f, stop, rpc) = (Arc::clone(&finalized), Arc::clone(&stop), rpc.clone());
        std::thread::spawn(move || while !stop.load(Ordering::Relaxed) {
            if let Ok(s) = rpc.slot("finalized") { f.store(s, Ordering::Relaxed); }
            std::thread::sleep(Duration::from_millis(100));
        })
    };
    let first = rpc.slot("confirmed")?.saturating_add(1);
    let (ltx, lrx) = mpsc::channel::<Landed>();
    let (rtx, rrx) = mpsc::channel::<(BlockRow, Vec<(String, bool)>)>();
    let follower = { let (rpc, stop) = (rpc.clone(), Arc::clone(&stop)); std::thread::spawn(move || follow(rpc, first, stop, ltx, rtx)) };

    let env = Env { prep, sink, bh, payers, o };
    let mut cu_seen: HashMap<&'static str, (u64, u64)> = HashMap::new(); // kind -> (units, count), to calibrate limits
    let dcom = u64::from(prep.params.dcom);
    let k = prep.accts.first().map_or(0, |a| a.pays.len());
    let mut ph = vec![Ph::Todo; n as usize];
    let mut pay_ix = vec![0usize; n as usize];
    let mut sent: HashMap<String, (Sent, usize)> = HashMap::new();
    let mut press: HashMap<(u32, usize), Instant> = HashMap::new();
    let mut done_at: Vec<(Duration, u64)> = Vec::new(); // press to final, and the reveal's slot
    let mut awaiting_final: Vec<(Instant, u64)> = Vec::new(); // landed reveals, until finality passes their slot
    let mut groups: HashMap<String, Vec<u32>> = HashMap::new(); // packed commit signature -> its accounts
    let mut payments_by_slot: HashMap<u64, u64> = HashMap::new();
    let (mut started, mut completed, mut failures) = (0u32, 0u64, 0u64);
    let mut packed_queue: Vec<u32> = Vec::new();
    let relayers: Vec<SigningKey> = (0..o.relayers.max(1)).map(|r| keys::relayer(m, r)).collect();
    let t0 = Instant::now();
    let offer = Duration::from_secs(o.seconds);
    let pipelined = o.mode == Mode::Pipelined;
    let mut last_progress = Instant::now();

    loop {
        let el = t0.elapsed();
        // offer new work at the rate, up to exactly rate x seconds (the clock is capped at the end of the offer)
        let offering = el < offer;
        {
            // reveals-only: every commit at once, so the reveals arrive together and the blocks measure reveals
            let due = if o.mode == Mode::Reveals { u64::from(n) } else { ((el.min(offer).as_secs_f64() * o.rate).round() as u64).min(u64::from(n)) };
            while u64::from(started) < due {
                let i = started;
                started = started.saturating_add(1);
                press.insert((i, 0), Instant::now());
                match o.mode {
                    Mode::Register => { env.send(env.register_tx(i), Sent::Register(i), &mut sent)?; }
                    Mode::Packed => packed_queue.push(i),
                    Mode::QuickPay => { env.send(env.quick_tx(i, 0), Sent::Quick(i, 0), &mut sent)?; }
                    _ => { env.send(env.commit_tx(i), Sent::Commit(i), &mut sent)?; }
                }
                if let Some(x) = ph.get_mut(i as usize) { *x = Ph::CommitSent; }
            }
            if o.mode == Mode::Packed {
                // full groups while offering; once the offer ends, whatever is left goes as one last smaller group
                while packed_queue.len() >= o.pack.max(1) || (!offering && !packed_queue.is_empty()) {
                    let take = packed_queue.len().min(o.pack.max(1));
                    let group: Vec<u32> = packed_queue.drain(..take).collect();
                    let r = relayers.get(group.first().copied().unwrap_or(0) as usize % relayers.len()).ok_or("no relayer")?;
                    let pk = r.verifying_key().to_bytes();
                    let ixs = group.iter().map(|&i| env.commit_ix(i, 0, &pk)).collect::<Result<Vec<_>, _>>()?;
                    let cu = o.cu_commit.saturating_mul(u32::try_from(group.len()).unwrap_or(1));
                    let s = env.send(sign(&[r], ixs, &env.blockhash(), cu, o.loaded), Sent::PackedCommit, &mut sent)?;
                    groups.insert(s, group);
                }
            }
        }
        // what landed
        while let Ok(l) = lrx.try_recv() {
            let Some(&(what, _)) = sent.get(&l.sig) else { continue };
            if l.ok {
                let k = match what { Sent::Register(_) => "register", Sent::Commit(_) => "commit", Sent::Reveal(..) => "reveal", Sent::PackedCommit => "packed_commit", Sent::PackedReveal => "packed_reveal", Sent::Quick(..) => "quick_pay" };
                let e = cu_seen.entry(k).or_insert((0, 0));
                *e = (e.0.saturating_add(l.cu), e.1.saturating_add(1));
            }
            match what {
                Sent::Register(i) | Sent::Commit(i) => {
                    let next = if !l.ok { Ph::Failed } else if matches!(what, Sent::Register(_)) { Ph::Done } else { Ph::Committed(l.slot) };
                    if !l.ok { failures = failures.saturating_add(1); }
                    if matches!(what, Sent::Register(_)) && l.ok { completed = completed.saturating_add(1); }
                    if let Some(x) = ph.get_mut(i as usize) { *x = next; }
                }
                Sent::PackedCommit => {
                    // every account in the group committed in this slot, or none did: it is one transaction
                    for &i in groups.get(&l.sig).into_iter().flatten() {
                        if let Some(x) = ph.get_mut(i as usize) { *x = if l.ok { Ph::Committed(l.slot) } else { Ph::Failed }; }
                        if !l.ok { failures = failures.saturating_add(1); }
                    }
                }
                Sent::PackedReveal => {
                    for &i in groups.get(&l.sig).into_iter().flatten() {
                        if !l.ok { failures = failures.saturating_add(1); if let Some(x) = ph.get_mut(i as usize) { *x = Ph::Failed; } continue; }
                        completed = completed.saturating_add(1);
                        *payments_by_slot.entry(l.slot).or_insert(0) += 1;
                        if let Some(t) = press.remove(&(i, 0)) { awaiting_final.push((t, l.slot)); }
                        if let Some(x) = ph.get_mut(i as usize) { *x = Ph::Done; }
                    }
                }
                Sent::Quick(i, kq) => {
                    // one transfer landed; the next carries the next counter, so it goes only now
                    let kq = usize::from(kq);
                    if !l.ok { failures = failures.saturating_add(1); if let Some(x) = ph.get_mut(i as usize) { *x = Ph::Failed; } continue; }
                    completed = completed.saturating_add(1);
                    *payments_by_slot.entry(l.slot).or_insert(0) += 1;
                    if let Some(t) = press.remove(&(i, kq)) { awaiting_final.push((t, l.slot)); }
                    let total = env.acct(i)?.quick.as_ref().map_or(0, |q| q.sigs.len());
                    if kq + 1 < total {
                        press.insert((i, kq + 1), Instant::now());
                        let next = u8::try_from(kq + 1).map_err(|_| "too many transfers")?;
                        env.send(env.quick_tx(i, kq + 1), Sent::Quick(i, next), &mut sent)?;
                    } else if let Some(x) = ph.get_mut(i as usize) { *x = Ph::Done; }
                }
                Sent::Reveal(i, p) => {
                    let p = usize::from(p);
                    if !l.ok { failures = failures.saturating_add(1); if let Some(x) = ph.get_mut(i as usize) { *x = Ph::Failed; } continue; }
                    completed = completed.saturating_add(1);
                    *payments_by_slot.entry(l.slot).or_insert(0) += 1;
                    if let Some(t) = press.remove(&(i, p)) { awaiting_final.push((t, l.slot)); }
                    let more = pipelined && p + 1 < k;
                    if more {
                        if let Some(x) = pay_ix.get_mut(i as usize) { *x = p + 1; }
                        press.insert((i, p + 1), Instant::now());
                    }
                    if let Some(x) = ph.get_mut(i as usize) { *x = if more { Ph::Committed(l.slot) } else { Ph::Done }; }
                }
            }
        }
        // press to final: the first time the finalized slot reaches the reveal's slot
        let f = finalized.load(Ordering::Relaxed);
        awaiting_final.retain(|&(t, slot)| if slot <= f { done_at.push((t.elapsed(), slot)); false } else { true });
        // release reveals whose windows have closed in the finalized view
        if !matches!(o.mode, Mode::Register | Mode::Commits | Mode::QuickPay) {
            let f = finalized.load(Ordering::Relaxed);
            let mut ready: Vec<u32> = Vec::new();
            for i in 0..n {
                let Some(&Ph::Committed(at)) = ph.get(i as usize) else { continue };
                if f < at.saturating_add(dcom) { continue; }
                if o.mode == Mode::Packed { ready.push(i); continue; }
                let p = pay_ix.get(i as usize).copied().unwrap_or(0);
                env.send(env.reveal_tx(i, p, pipelined), Sent::Reveal(i, u8::try_from(p).unwrap_or(0)), &mut sent)?;
                if let Some(x) = ph.get_mut(i as usize) { *x = Ph::RevealSent; }
            }
            // packed: as many ready reveals per relayer transaction as fit in 4,096 bytes
            let mut rest = ready.as_slice();
            while let Some(&first) = rest.first() {
                let r = relayers.get(first as usize % relayers.len()).ok_or("no relayer")?;
                let pk = r.verifying_key().to_bytes();
                let mut take = 1usize;
                let mut best = None;
                while take <= rest.len() {
                    let group = rest.get(..take).ok_or("range")?;
                    let ixs = group.iter().map(|&i| env.reveal_ix(i, 0, &pk)).collect::<Result<Vec<_>, _>>()?;
                    let cu = o.cu_reveal.saturating_mul(u32::try_from(take).unwrap_or(1));
                    match sign(&[r], ixs, &env.blockhash(), cu, o.loaded) {
                        Ok(t) => { best = Some((t, take)); take = take.saturating_add(1); }
                        Err(_) => break,
                    }
                }
                let Some((built, k)) = best else { return Err(format!("a single reveal for account {first} does not fit")) };
                let group: Vec<u32> = rest.get(..k).ok_or("range")?.to_vec();
                let s = env.send(Ok(built), Sent::PackedReveal, &mut sent)?;
                for &i in &group { if let Some(x) = ph.get_mut(i as usize) { *x = Ph::RevealSent; } }
                groups.insert(s, group);
                rest = rest.get(k..).unwrap_or(&[]);
            }
        }
        let open = ph.iter().filter(|x| matches!(x, Ph::CommitSent | Ph::Committed(_) | Ph::RevealSent)).count();
        if last_progress.elapsed() > Duration::from_secs(5) {
            eprintln!("  {:>4} s  offered {started}  completed {completed}  failed {failures}  in flight {open}  sent {}  send errors {}",
                      t0.elapsed().as_secs(), sink.sent(), sink.failed());
            last_progress = Instant::now();
        }
        let finished = el >= offer && ((open == 0 && awaiting_final.is_empty()) || o.mode == Mode::Commits);
        if finished || el > offer.saturating_add(Duration::from_secs(120)) { break; }
        std::thread::sleep(Duration::from_millis(20));
    }

    // let the follower catch up with the last blocks, then stop everything
    std::thread::sleep(Duration::from_secs(3));
    stop.store(true, Ordering::Relaxed);
    let _ = (bh_thread.join(), fin_thread.join(), follower.join());

    let cu_mean: HashMap<&str, u64> = cu_seen.iter().map(|(k, (u, c))| (*k, u.checked_div(*c).unwrap_or(0))).collect();
    report(&o.out, o.mode, &rrx, &sent, &payments_by_slot, &done_at, completed, failures, sink, &cu_mean)
}

#[allow(clippy::too_many_arguments)]
fn report(out: &str, mode: Mode, rows: &mpsc::Receiver<(BlockRow, Vec<(String, bool)>)>, sent: &HashMap<String, (Sent, usize)>,
          by_slot: &HashMap<u64, u64>, done_at: &[(Duration, u64)], completed: u64, failures: u64, sink: &dyn Sink,
          cu_mean: &HashMap<&str, u64>) -> Result<(), String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{out}: {e}"))?;
    let mut csv = String::from("slot,txs,votes,ours_ok,ours_err,ours_bytes,cu,payments\n");
    let mut all: Vec<BlockRow> = Vec::new();
    while let Ok((mut row, sigs)) = rows.try_recv() {
        for (s, ok) in &sigs {
            let Some(&(_, len)) = sent.get(s) else { continue };
            if *ok { row.ours_ok = row.ours_ok.saturating_add(1); } else { row.ours_err = row.ours_err.saturating_add(1); }
            row.ours_bytes = row.ours_bytes.saturating_add(len as u64);
        }
        row.payments = by_slot.get(&row.slot).copied().unwrap_or(0);
        csv.push_str(&format!("{},{},{},{},{},{},{},{}\n", row.slot, row.txs, row.votes, row.ours_ok, row.ours_err, row.ours_bytes, row.cu, row.payments));
        all.push(row);
    }
    std::fs::write(format!("{out}/blocks.csv"), csv).map_err(|e| format!("{out}: {e}"))?;
    // the span runs from the first block carrying our transactions to the last; a slot in it with no block is skipped
    let busy: Vec<&BlockRow> = all.iter().filter(|r| r.ours_ok.saturating_add(r.ours_err) > 0).collect();
    let (lo, hi) = (busy.first().map_or(0, |r| r.slot), busy.last().map_or(0, |r| r.slot));
    let span = if busy.is_empty() { 0 } else { hi.saturating_sub(lo).saturating_add(1) };
    let in_span = all.iter().filter(|r| r.slot >= lo && r.slot <= hi).count() as u64;
    let produced = busy.len() as u64;
    let pay_blocks: Vec<u64> = all.iter().map(|r| r.payments).filter(|&p| p > 0).collect();
    let mut lat: Vec<f64> = done_at.iter().map(|(d, _)| d.as_secs_f64()).collect();
    lat.sort_by(f64::total_cmp);
    let pct = |q: f64| -> f64 { lat.get(((lat.len() as f64 - 1.0) * q).round().max(0.0) as usize).copied().unwrap_or(0.0) };
    let tx_per_block = if produced > 0 { busy.iter().map(|r| r.ours_ok).sum::<u64>() as f64 / produced as f64 } else { 0.0 };
    let bytes_per_block = if produced > 0 { busy.iter().map(|r| r.ours_bytes).sum::<u64>() as f64 / produced as f64 } else { 0.0 };
    let cu_per_block = if produced > 0 { busy.iter().map(|r| r.cu).sum::<u64>() as f64 / produced as f64 } else { 0.0 };
    let pay_slots: u64 = by_slot.values().sum();
    let secs = span as f64 * 0.4;
    let summary = serde_json::json!({
        "mode": format!("{mode:?}"), "completed": completed, "failed": failures,
        "sink_sent": sink.sent(), "sink_failed": sink.failed(),
        "blocks_with_our_txs": produced, "span_slots": span, "blocks_in_span": in_span, "skipped_in_span": span.saturating_sub(in_span),
        "max_payments_in_a_block": pay_blocks.iter().max().copied().unwrap_or(0),
        "mean_payments_per_paying_block": if pay_blocks.is_empty() { 0.0 } else { pay_blocks.iter().sum::<u64>() as f64 / pay_blocks.len() as f64 },
        "our_tx_per_block": tx_per_block, "our_bytes_per_block": bytes_per_block, "cu_per_block": cu_per_block,
        "payments_per_second_over_span": if secs > 0.0 { pay_slots as f64 / secs } else { 0.0 },
        "mean_cu_by_kind": cu_mean,
        "press_to_final_s": { "p50": pct(0.5), "p95": pct(0.95), "n": lat.len() },
    });
    std::fs::write(format!("{out}/summary.json"), serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?)
        .map_err(|e| format!("{out}: {e}"))?;
    println!("{}", serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?);
    Ok(())
}
