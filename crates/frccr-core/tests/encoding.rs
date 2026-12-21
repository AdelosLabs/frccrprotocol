//! The action encoding is canonical. Two properties, over generated and mutated inputs:
//!
//! 1. Round trip: for every well-formed action `a`, `decode(encode(a)) == a`. So `encode` is injective on actions:
//!    a commitment to the bytes is a commitment to the action.
//! 2. Canonical: for every byte string `x` the decoder accepts, `encode(decode(x)) == x`. So the decoder is
//!    injective on what it accepts: two different strings never execute as the same action, which is the `ε_can`
//!    term of the paper being zero for this decoder.
//!
//! Kani proves the wallet's decoding panic-free on small bounds (crates/frccr-kani); this test covers the full grammar
//! by sampling, which is evidence and not a proof.

use frccr_core::{Action, Kind, Meta, MAX_BATCH};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn bytes<const L: usize>(&mut self) -> [u8; L] { let mut b = [0u8; L]; for x in b.iter_mut() { *x = self.next() as u8; } b }
    fn u64(&mut self) -> u64 { match self.below(4) { 0 => 0, 1 => u64::MAX, _ => self.next() } }
}

/// A kind the decoder accepts at this depth: Rotate, Batch and Solo only at top level, no Solo inside Solo.
fn kind(r: &mut Rng, top: bool, in_solo: bool) -> Kind {
    loop {
        let k = match r.below(10) {
            0 => Kind::Transfer { to: r.bytes(), lamports: r.u64() },
            1 => {
                let metas = (0..r.below(6)).map(|_| Meta { pubkey: r.bytes(), is_signer: r.below(2) == 1, is_writable: r.below(2) == 1 }).collect();
                let data = (0..r.below(80)).map(|_| r.next() as u8).collect();
                Kind::Invoke { program: r.bytes(), metas, data }
            }
            2 if top => Kind::Rotate { main_root: r.bytes(), rec_root: r.bytes() },
            3 => Kind::Noop,
            4 if top => Kind::Batch((0..1 + r.below(MAX_BATCH as u64)).map(|_| kind(r, false, false)).collect()),
            5 => Kind::Tip { lamports: r.u64() },
            6 => Kind::SessionGrant { key: r.bytes(), expires_slot: r.u64(), cap: r.u64() },
            7 => Kind::SessionRevoke,
            8 => Kind::SessionGrantFalcon { pk_hash: r.bytes(), expires_slot: r.u64(), cap: r.u64() },
            9 if top && !in_solo => Kind::Solo(Box::new(kind(r, true, true))),
            _ => continue,
        };
        return k;
    }
}

fn action(r: &mut Rng) -> Action {
    Action { cluster: r.bytes(), program: r.bytes(), label: r.bytes(), epoch: r.next() as u32, track: r.next() as u8, i: r.u64(),
             request_id: r.bytes(), next_root: r.bytes(), kind: kind(r, true, false) }
}

#[test]
fn every_action_round_trips() {
    let mut r = Rng(0x5eed_0001);
    let (mut ok, mut long) = (0, 0);
    for _ in 0..100_000 {
        let a = action(&mut r);
        let b = a.encode();
        match Action::decode(&b) {
            Ok(d) => { assert_eq!(d, a); ok += 1; }
            Err(e) => { assert!(b.len() > 1024, "{e:?} for {} bytes", b.len()); long += 1; }
        }
    }
    println!("round trip: {ok} decoded equal, {long} over the 1,024-byte limit");
    assert!(ok > 90_000);
}

#[test]
fn every_accepted_string_is_canonical() {
    let mut r = Rng(0x5eed_0002);
    let (mut accepted, mut tried) = (0u64, 0u64);
    for _ in 0..40_000 {
        let base = action(&mut r).encode();
        for _ in 0..8 {
            let mut x = base.clone();
            for _ in 0..1 + r.below(3) {
                let n = x.len() as u64;
                match r.below(5) {
                    0 if n > 0 => { let p = r.below(n) as usize; x[p] = r.next() as u8; }                  // replace a byte
                    1 if n > 0 => { let p = r.below(n) as usize; x[p] ^= 1 << r.below(8); }               // flip a bit
                    2 => { let p = r.below(n + 1) as usize; x.insert(p, r.next() as u8); }               // insert
                    3 if n > 0 => { x.remove(r.below(n) as usize); }                                     // delete
                    _ => { let keep = r.below(n + 1) as usize; x.truncate(keep); }                        // cut short
                }
            }
            tried += 1;
            if let Ok(a) = Action::decode(&x) { assert_eq!(a.encode(), x, "accepted a non-canonical string"); accepted += 1; }
        }
    }
    println!("canonical: {accepted} of {tried} mutated strings were accepted, all re-encode to themselves");
    assert!(accepted > 10_000, "the mutations should often stay valid");
}
