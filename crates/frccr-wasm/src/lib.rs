//! FR-CCR wallet core as a WebAssembly module. Plain exported functions over linear memory, so any host can load it
//! with nothing but `WebAssembly.instantiate` (no generated glue, no binding tool to pin).
//!
//! Calling convention: the host allocates input with `alloc`, calls a function, then reads the result from
//! `out_ptr()` / `out_len()` (valid until the next call). Return codes: 0 ok, nonzero error.

use frccr_core as fr;
use frccr_wallet::{CommitOut, Decision, Wallet, WalletError};
use std::cell::RefCell;

thread_local! {
    static WALLETS: RefCell<Vec<Option<Wallet>>> = const { RefCell::new(Vec::new()) };
    static OUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

fn set_out(v: Vec<u8>) { OUT.with(|o| *o.borrow_mut() = v); }
unsafe fn input<'a>(ptr: *const u8, len: u32) -> &'a [u8] { std::slice::from_raw_parts(ptr, len as usize) }

#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len as usize);
    let p = v.as_mut_ptr();
    std::mem::forget(v);
    p
}
/// # Safety
/// `ptr` must come from `alloc(len)`.
#[no_mangle]
pub unsafe extern "C" fn dealloc(ptr: *mut u8, len: u32) { drop(Vec::from_raw_parts(ptr, 0, len as usize)); }
#[no_mangle]
pub extern "C" fn out_ptr() -> *const u8 { OUT.with(|o| o.borrow().as_ptr()) }
#[no_mangle]
pub extern "C" fn out_len() -> u32 { OUT.with(|o| o.borrow().len() as u32) }

/// label(key[64]) -> out = label[32]
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn label(ptr: *const u8, len: u32) -> u32 {
    let k = input(ptr, len);
    let Ok(key) = <fr::Key>::try_from(k) else { return 1 };
    set_out(fr::label(&key).to_vec());
    0
}

fn params(b: &[u8]) -> Option<fr::Params> {
    if b.len() != 55 { return None; }
    Some(fr::Params {
        cluster: b[0..32].try_into().ok()?, a_log2: b[32], m: b[33],
        dcom: u32::from_le_bytes(b[34..38].try_into().ok()?), drev: u32::from_le_bytes(b[38..42].try_into().ok()?),
        d0: u64::from_le_bytes(b[42..50].try_into().ok()?), g: u32::from_le_bytes(b[50..54].try_into().ok()?), cap: b[54],
    })
}

/// wallet_new(key[64] | label[32] | track u8 | program[32] | params[55]) -> out = handle u32 LE
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wallet_new(ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    if b.len() != fr::KEY_LEN + 32 + 1 + 32 + 55 { return 1; }
    let k = fr::KEY_LEN;
    let key: fr::Key = b[0..k].try_into().unwrap();
    let lbl: [u8; 32] = b[k..k + 32].try_into().unwrap();
    let track = b[k + 32];
    let program: [u8; 32] = b[k + 33..k + 65].try_into().unwrap();
    let Some(p) = params(&b[k + 65..k + 120]) else { return 2 };
    if !p.validate() || track > 1 { return 3; }
    let h = WALLETS.with(|w| { let mut w = w.borrow_mut(); w.push(Some(Wallet::new(key, lbl, track, p, program))); (w.len() - 1) as u32 });
    set_out(h.to_le_bytes().to_vec());
    0
}

/// Forget a wallet (drops its key and cache).
#[no_mangle]
pub extern "C" fn wallet_free(h: u32) { WALLETS.with(|w| { if let Some(s) = w.borrow_mut().get_mut(h as usize) { *s = None; } }); }

fn with_wallet<R>(h: u32, f: impl FnOnce(&mut Wallet) -> R) -> Option<R> {
    WALLETS.with(|w| w.borrow_mut().get_mut(h as usize).and_then(|s| s.as_mut()).map(f))
}

/// wallet_root(h, epoch, i) -> out = root[48]
#[no_mangle]
pub extern "C" fn wallet_root(h: u32, epoch: u32, i: u64) -> u32 {
    match with_wallet(h, |w| w.root(epoch, i).ok()).flatten() { Some(r) => { set_out(r.to_vec()); 0 } None => 1 }
}

/// wallet_decide(h, input) where input =
///   request_id[16] | kind_len u32 | kind | latest_len u32 | latest | latest_slot u64 | has_final u8 [| final_len u32 | final | final_slot u64]
///   [| next_id[16] | next_kind_len u32 | next_kind]   (optional: the request to pipeline after this one)
/// out = tag u8 (0 done, 1 wait, 2 act)
///   act: has_commit u8 [| track u8 | i u64 | j u32 | digest[48]] | has_reveal u8 [| track u8 | i u64 | j u32 | secret[48] | head[48] | n u16 | path[48*n] | action_len u32 | action]
///        | has_next_commit u8 [| track u8 | i u64 | j u32 | digest[48]]   (the next request's commit, for the reveal's transaction)
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wallet_decide(h: u32, ptr: *const u8, len: u32) -> u32 { decide_with(h, input(ptr, len), None) }

/// wallet_set_strict(h, on): quantum-strict release (docs/QUANTUM-STRICT.md). 0 ok, 2 no such wallet, 3 refused
/// (the account's reveal phase is shorter than three checkpoints).
#[no_mangle]
pub extern "C" fn wallet_set_strict(h: u32, on: u32) -> u32 {
    match with_wallet(h, |w| w.set_quantum_strict(on != 0)) { None => 2, Some(Err(_)) => 3, Some(Ok(())) => 0 }
}

/// wallet_decide_pq(h, input) where input = has_pq u8 [| pq_slot u64] | (the input of wallet_decide). `pq_slot` is the
/// slot Afterglow's checkpoint proves, read in the same snapshot as the finalized view and agreed by every provider.
/// Output as wallet_decide.
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wallet_decide_pq(h: u32, ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    let (pq, rest) = match b.split_first() {
        Some((0, r)) => (None, r),
        Some((1, r)) if r.len() >= 8 => (Some(u64::from_le_bytes(r[..8].try_into().unwrap_or([0; 8]))), &r[8..]),
        _ => return 1,
    };
    decide_with(h, rest, pq)
}

fn decide_with(h: u32, b: &[u8], pq: Option<u64>) -> u32 {
    let mut p = 0usize;
    let mut take = |n: usize| -> Option<&[u8]> { if p + n > b.len() { None } else { let s = &b[p..p + n]; p += n; Some(s) } };
    let parsed = (|| {
        let id: [u8; 16] = take(16)?.try_into().ok()?;
        let kl = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
        let kind = take(kl)?.to_vec();
        let ll = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
        let latest = take(ll)?.to_vec();
        let ls = u64::from_le_bytes(take(8)?.try_into().ok()?);
        let fin = if take(1)?[0] == 1 {
            let fl = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
            let fb = take(fl)?.to_vec();
            let fs = u64::from_le_bytes(take(8)?.try_into().ok()?);
            Some((fb, fs))
        } else { None };
        let next = match take(16) {
            None => None,
            Some(nid) => {
                let nid: [u8; 16] = nid.try_into().ok()?;
                let nl = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
                Some((nid, take(nl)?.to_vec()))
            }
        };
        Some((id, kind, latest, ls, fin, next))
    })();
    let Some((id, kind, latest, ls, fin, next)) = parsed else { return 1 };
    let r = with_wallet(h, |w| -> Result<(Decision, Option<CommitOut>), WalletError> {
        let d = w.decide_pq(id, &kind, (&latest, ls), fin.as_ref().map(|(fb, fs)| (fb.as_slice(), *fs)), pq)?;
        let nc = match (&d, &next) {
            (Decision::Act { reveal: Some(rv), .. }, Some((nid, nk))) => w.next_commit(rv, *nid, nk)?,
            _ => None,
        };
        Ok((d, nc))
    });
    // 4: quantum-strict and no checkpoint is being made, so the wallet waits without committing
    let (d, nc) = match r { None => return 2, Some(Err(WalletError::NoCheckpoint)) => return 4, Some(Err(_)) => return 3, Some(Ok(x)) => x };
    let mut o = vec![];
    match d {
        Decision::Done => o.push(0),
        Decision::Wait => o.push(1),
        Decision::Act { commit, reveal } => {
            o.push(2);
            match commit {
                Some(c) => { o.push(1); o.push(c.track); o.extend_from_slice(&c.i.to_le_bytes()); o.extend_from_slice(&c.j.to_le_bytes()); o.extend_from_slice(&c.digest); }
                None => o.push(0),
            }
            match reveal {
                Some(r) => {
                    o.push(1); o.push(r.track); o.extend_from_slice(&r.i.to_le_bytes()); o.extend_from_slice(&r.j.to_le_bytes());
                    o.extend_from_slice(&r.secret); o.extend_from_slice(&r.head);
                    o.extend_from_slice(&(r.path.len() as u16).to_le_bytes());
                    for x in &r.path { o.extend_from_slice(x); }
                    o.extend_from_slice(&(r.action.len() as u32).to_le_bytes()); o.extend_from_slice(&r.action);
                }
                None => o.push(0),
            }
            match nc {
                Some(c) => { o.push(1); o.push(c.track); o.extend_from_slice(&c.i.to_le_bytes()); o.extend_from_slice(&c.j.to_le_bytes()); o.extend_from_slice(&c.digest); }
                None => o.push(0),
            }
        }
    }
    set_out(o);
    0
}

/// falcon_session_key(key[64] | label[32] | epoch u32 | n u32) -> out = sk | pk[897]
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn falcon_session_key(ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    let k = fr::KEY_LEN;
    if b.len() != k + 32 + 8 { return 1; }
    let key: fr::Key = b[..k].try_into().unwrap();
    let lbl: [u8; 32] = b[k..k + 32].try_into().unwrap();
    let epoch = u32::from_le_bytes(b[k + 32..k + 36].try_into().unwrap());
    let n = u32::from_le_bytes(b[k + 36..k + 40].try_into().unwrap());
    let (sk, pk) = frccr_falcon::keypair(&frccr_falcon::seed(&key, &lbl, epoch, n));
    set_out([sk, pk].concat());
    0
}

/// falcon_sign(sk | rnd[32] | msg) -> out = signature
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn falcon_sign(ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    let s = frccr_falcon::SK_LEN;
    if b.len() < s + 32 { return 1; }
    match frccr_falcon::sign(&b[..s], &b[s + 32..], &b[s..s + 32]) { Some(sig) => { set_out(sig); 0 } None => 2 }
}

/// falcon_prepare(pk[897]) -> out = the prepared key (1088 bytes), which a session payment carries
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn falcon_prepare(ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    match frccr_falcon::prepare(b) { Some(p) => { set_out(p); 0 } None => 1 }
}

/// falcon_key_hash(pk[897]) -> out = 32 bytes: what a grant names, the hash of the prepared key
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn falcon_key_hash(ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    match frccr_falcon::key_hash(b) { Some(h) => { set_out(h.to_vec()); 0 } None => 1 }
}

/// falcon_session_msg(program[32] | label[32] | epoch u32 | seq u64 | to[32] | lamports u64) -> out = the 48-byte message
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn falcon_session_msg(ptr: *const u8, len: u32) -> u32 {
    let b = input(ptr, len);
    if b.len() != 32 + 32 + 4 + 8 + 32 + 8 { return 1; }
    let a32 = |o: usize| -> [u8; 32] { b[o..o + 32].try_into().unwrap() };
    let epoch = u32::from_le_bytes(b[64..68].try_into().unwrap());
    let seq = u64::from_le_bytes(b[68..76].try_into().unwrap());
    let lamports = u64::from_le_bytes(b[108..116].try_into().unwrap());
    set_out(fr::falcon_session_msg(&a32(0), &a32(32), epoch, seq, &a32(76), lamports).to_vec());
    0
}
