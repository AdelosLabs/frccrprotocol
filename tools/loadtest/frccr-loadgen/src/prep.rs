//! Everything a run sends, worked out before the clock starts: for each account its label, vault, both roots, and
//! for each payment the commitment, secret, head, path and action. Trees are built, read and wiped here (a 2^16 tree
//! is about 6 MB; 100,000 of them would not fit), so a run holds only about 2 KB per payment.

use crate::keys::{self, Master};
use frccr_core::{self as fr, Digest, Params};
use frccr_engine::{ix, sol::Pubkey};
use frccr_wallet::Wallet;
use std::io::{BufReader, BufWriter, Read, Write};

/// Each payment moves this much to a fresh address: above the rent-exempt minimum for an empty account.
pub const AMOUNT: u64 = 1_000_000;
const MAGIC: &[u8; 8] = b"FRLG\x02\0\0\0";
/// Quick pay grants run this long: the run decides when transfers stop, not the expiry.
const GRANT_EXPIRES: u64 = u64::MAX;

pub struct Pay { pub rid: [u8; 16], pub c: Digest, pub s: Digest, pub hd: Digest, pub path: Vec<Digest>, pub tau: Vec<u8>, pub to: Vec<Pubkey>,
                /// Quick pay: this payment grants a Falcon-512 session key instead (its prepared key's hash, expiry, cap).
                pub grant: Option<([u8; 32], u64, u64)> }

/// Quick pay transfers for one account, signed before the clock starts: transfer k carries counter k.
pub struct Quick { pub prepared: Vec<u8>, pub sigs: Vec<Vec<u8>>, pub to: Vec<Pubkey> }

impl Pay {
    /// The action's kind, rebuilt from the recipients: one transfer, or a batch of them.
    pub fn kind(&self) -> fr::Kind {
        if let Some((pk_hash, expires_slot, cap)) = self.grant { return fr::Kind::SessionGrantFalcon { pk_hash, expires_slot, cap }; }
        let t = |to: &Pubkey| fr::Kind::Transfer { to: *to, lamports: AMOUNT };
        match self.to.as_slice() { [one] => t(one), many => fr::Kind::Batch(many.iter().map(t).collect()) }
    }
}

pub struct Acct { pub label: [u8; 32], pub vault: Pubkey, pub main_root: Digest, pub rec_root: Digest, pub pays: Vec<Pay>, pub quick: Option<Quick> }

pub struct Prep { pub params: Params, pub program: Pubkey, pub accts: Vec<Acct> }

pub struct Config { pub count: u32, pub payments: u8, pub batch: u8, pub params: Params, pub program: Pubkey, pub threads: usize,
                   /// Quick pay transfers per account; when above 0 the account's one payment is the grant.
                   pub falcon: u8 }

fn one(m: &Master, i: u32, c: &Config) -> Result<Acct, String> {
    let key = keys::owner(m, i, fr::TRACK_MAIN);
    let label = fr::label(&key);
    let vault = ix::vault_address(&c.program, &label)?;
    let mut main = Wallet::new(key, label, fr::TRACK_MAIN, c.params, c.program);
    let mut rec = Wallet::new(keys::owner(m, i, fr::TRACK_RECOVERY), label, fr::TRACK_RECOVERY, c.params, c.program);
    let err = |e| format!("account {i}: {e:?}");
    let main_root = main.root(0, 0).map_err(err)?;
    let rec_root = rec.root(0, 0).map_err(err)?;
    drop(rec); // wipes its tree
    let mut pays = Vec::with_capacity(usize::from(c.payments));
    // quick pay: the session key for cell 0, derived as every wallet derives it (frccr-engine session_key)
    let falcon = if c.falcon > 0 {
        let seed = zeroize::Zeroizing::new(main.session_seed(frccr_wallet::SCHEME_FALCON512, 0, 0));
        let (sk, pk) = frccr_falcon::keypair(seed.as_slice());
        let sk = zeroize::Zeroizing::new(sk);
        let prepared = frccr_falcon::prepare(&pk).ok_or_else(|| format!("account {i}: the Falcon key does not decode"))?;
        let mut sigs = Vec::with_capacity(usize::from(c.falcon));
        let mut to = Vec::with_capacity(usize::from(c.falcon));
        for k in 0..c.falcon {
            let dest = keys::recipient(m, i, 1, k);
            let msg = fr::falcon_session_msg(&c.program, &label, 0, u64::from(k), &dest, AMOUNT);
            sigs.push(frccr_falcon::sign(&sk, &msg, &frccr_engine::sol::random::<32>()).ok_or("Falcon signing failed")?);
            to.push(dest);
        }
        let cap = AMOUNT.saturating_mul(u64::from(c.falcon));
        Some((Quick { prepared: prepared.clone(), sigs, to }, (fr::falcon_key_hash(&prepared), GRANT_EXPIRES, cap)))
    } else { None };
    for p in 0..c.payments {
        let cell = u64::from(p);
        let grant = if p == 0 { falcon.as_ref().map(|(_, g)| *g) } else { None };
        let to: Vec<Pubkey> = if grant.is_some() { vec![] } else { (0..c.batch).map(|k| keys::recipient(m, i, p, k)).collect() };
        let mut rid = [0u8; 16];
        rid[..4].copy_from_slice(&i.to_le_bytes());
        rid[4] = p;
        let draft = Pay { rid, c: [0; 48], s: [0; 48], hd: [0; 48], path: vec![], tau: vec![], to, grant };
        let tau = main.action(0, cell, rid, &draft.kind().encode()).map_err(err)?;
        let (s, hd, path) = main.claim_parts(0, cell, 0).map_err(err)?;
        let c_ = fr::commitment(&main.ctx(0, cell, 0), &tau, &s);
        pays.push(Pay { c: c_, s, hd, path, tau, ..draft });
    }
    Ok(Acct { label, vault, main_root, rec_root, pays, quick: falcon.map(|(q, _)| q) })
}

/// Build every account on `threads` threads, in index order.
pub fn build(m: &Master, c: &Config) -> Result<Prep, String> {
    let t = c.threads.max(1);
    let done = std::sync::atomic::AtomicU32::new(0);
    let parts: Vec<Result<Vec<(u32, Acct)>, String>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..t).map(|w| {
            let done = &done;
            sc.spawn(move || {
                let mut out = Vec::new();
                let mut i = u32::try_from(w).map_err(|_| "too many threads".to_string())?;
                while i < c.count {
                    out.push((i, one(m, i, c)?));
                    let n = done.fetch_add(1, std::sync::atomic::Ordering::Relaxed).saturating_add(1);
                    if n % 1000 == 0 { eprintln!("  prepared {n} of {}", c.count); }
                    i = i.saturating_add(u32::try_from(t).map_err(|_| "too many threads".to_string())?);
                }
                Ok(out)
            })
        }).collect();
        hs.into_iter().map(|h| h.join().unwrap_or_else(|_| Err("a worker panicked".into()))).collect()
    });
    let mut all = Vec::with_capacity(usize::try_from(c.count).unwrap_or(0));
    for p in parts { all.extend(p?); }
    all.sort_by_key(|(i, _)| *i);
    Ok(Prep { params: c.params, program: c.program, accts: all.into_iter().map(|(_, a)| a).collect() })
}

fn u8_of(n: usize, what: &str) -> Result<u8, String> { u8::try_from(n).map_err(|_| format!("{what} too long")) }

pub fn save(p: &Prep, path: &str) -> Result<(), String> {
    let f = std::fs::File::create(path).map_err(|e| format!("{path}: {e}"))?;
    let mut w = BufWriter::new(f);
    let mut put = |b: &[u8]| w.write_all(b).map_err(|e| format!("{path}: {e}"));
    put(MAGIC)?;
    put(&p.params.encode())?;
    put(&p.program)?;
    put(&u32::try_from(p.accts.len()).map_err(|_| "too many accounts")?.to_le_bytes())?;
    for a in &p.accts {
        put(&a.label)?; put(&a.vault)?; put(&a.main_root)?; put(&a.rec_root)?;
        put(&[u8_of(a.pays.len(), "payments")?])?;
        for q in &a.pays {
            put(&q.rid)?; put(&q.c)?; put(&q.s)?; put(&q.hd)?;
            put(&[u8_of(q.path.len(), "path")?])?;
            for d in &q.path { put(d)?; }
            put(&u16::try_from(q.tau.len()).map_err(|_| "action too long")?.to_le_bytes())?;
            put(&q.tau)?;
            put(&[u8_of(q.to.len(), "recipients")?])?;
            for t in &q.to { put(t)?; }
            match q.grant {
                Some((h, e, cap)) => { put(&[1])?; put(&h)?; put(&e.to_le_bytes())?; put(&cap.to_le_bytes())?; }
                None => put(&[0])?,
            }
        }
        match &a.quick {
            Some(qk) => {
                put(&[1])?;
                put(&u16::try_from(qk.prepared.len()).map_err(|_| "prepared key too long")?.to_le_bytes())?;
                put(&qk.prepared)?;
                put(&[u8_of(qk.sigs.len(), "transfers")?])?;
                for (sig, to) in qk.sigs.iter().zip(&qk.to) {
                    put(&u16::try_from(sig.len()).map_err(|_| "signature too long")?.to_le_bytes())?;
                    put(sig)?; put(to)?;
                }
            }
            None => put(&[0])?,
        }
    }
    w.flush().map_err(|e| format!("{path}: {e}"))
}

struct R<T: Read>(T, String);
impl<T: Read> R<T> {
    fn arr<const K: usize>(&mut self) -> Result<[u8; K], String> {
        let mut b = [0u8; K];
        self.0.read_exact(&mut b).map_err(|e| format!("{}: {e}", self.1))?;
        Ok(b)
    }
    fn vec(&mut self, n: usize) -> Result<Vec<u8>, String> {
        let mut b = vec![0u8; n];
        self.0.read_exact(&mut b).map_err(|e| format!("{}: {e}", self.1))?;
        Ok(b)
    }
}

pub fn load(path: &str) -> Result<Prep, String> {
    let f = std::fs::File::open(path).map_err(|e| format!("{path}: {e}"))?;
    let mut r = R(BufReader::new(f), path.to_string());
    if &r.arr::<8>()? != MAGIC { return Err(format!("{path}: not a load-test preparation")); }
    let pb = r.arr::<55>()?;
    let params = decode_params(&pb).ok_or_else(|| format!("{path}: parameters do not validate"))?;
    let program = r.arr::<32>()?;
    let n = u32::from_le_bytes(r.arr::<4>()?);
    let mut accts = Vec::with_capacity(usize::try_from(n).unwrap_or(0));
    for _ in 0..n {
        let (label, vault, main_root, rec_root) = (r.arr::<32>()?, r.arr::<32>()?, r.arr::<48>()?, r.arr::<48>()?);
        let [k] = r.arr::<1>()?;
        let mut pays = Vec::with_capacity(usize::from(k));
        for _ in 0..k {
            let (rid, c, s, hd) = (r.arr::<16>()?, r.arr::<48>()?, r.arr::<48>()?, r.arr::<48>()?);
            let [pl] = r.arr::<1>()?;
            let path = (0..pl).map(|_| r.arr::<48>()).collect::<Result<Vec<_>, _>>()?;
            let tl = u16::from_le_bytes(r.arr::<2>()?);
            let tau = r.vec(usize::from(tl))?;
            let [nt] = r.arr::<1>()?;
            let to = (0..nt).map(|_| r.arr::<32>()).collect::<Result<Vec<_>, _>>()?;
            let grant = match r.arr::<1>()? {
                [0] => None,
                [1] => Some((r.arr::<32>()?, u64::from_le_bytes(r.arr::<8>()?), u64::from_le_bytes(r.arr::<8>()?))),
                _ => return Err(format!("{}: bad grant tag", r.1)),
            };
            pays.push(Pay { rid, c, s, hd, path, tau, to, grant });
        }
        let quick = match r.arr::<1>()? {
            [0] => None,
            [1] => {
                let pl = u16::from_le_bytes(r.arr::<2>()?);
                let prepared = r.vec(usize::from(pl))?;
                let [nq] = r.arr::<1>()?;
                let (mut sigs, mut to) = (Vec::new(), Vec::new());
                for _ in 0..nq {
                    let sl = u16::from_le_bytes(r.arr::<2>()?);
                    sigs.push(r.vec(usize::from(sl))?);
                    to.push(r.arr::<32>()?);
                }
                Some(Quick { prepared, sigs, to })
            }
            _ => return Err(format!("{}: bad quick pay tag", r.1)),
        };
        accts.push(Acct { label, vault, main_root, rec_root, pays, quick });
    }
    Ok(Prep { params, program, accts })
}

/// The 55-byte layout `Params::encode` writes.
fn decode_params(b: &[u8; 55]) -> Option<Params> {
    let u32_at = |o: usize| b.get(o..o + 4).and_then(|s| s.try_into().ok()).map(u32::from_le_bytes);
    let u64_at = |o: usize| b.get(o..o + 8).and_then(|s| s.try_into().ok()).map(u64::from_le_bytes);
    let p = Params { cluster: b.get(..32)?.try_into().ok()?, a_log2: *b.get(32)?, m: *b.get(33)?, dcom: u32_at(34)?,
                     drev: u32_at(38)?, d0: u64_at(42)?, g: u32_at(50)?, cap: *b.get(54)? };
    (p.encode() == b.as_slice() && p.validate()).then_some(p)
}
