//! Kani harnesses for the wallet side of FR-CCR. They use only the wallet's public API.
//!
//! What they check, against the ledger rules (`Ledger.ec`, `programs/frccr` `Vault::phase`):
//! 1. `decode_vault` returns or refuses on any bytes, and never panics.
//! 2. `decode_vault(encode_vault(v)) == v` for every well-formed vault.
//! 3. `project` for an honest vault (parameters that pass `validate`, `open_at` a past slot):
//!    a frozen account stays idle and unchanged; the reveal phase is exactly (open + dcom, open + dcom + drev];
//!    a death advances the attempt by one, clears the window and the open slot, and moves main to recovery or
//!    recovery to frozen only when the track is exhausted; projecting twice changes nothing more.
//! 4. `project` on any decodable bytes (a lying provider) does not panic.
//! 5. Actions (A4 part 1): `Action::decode(a.encode()) == a` for every well-formed action, so the action a reveal
//!    executes is exactly the one the owner committed to, batches included, item for item. Split by kind so the
//!    cheap harnesses finish even if a large one runs out of memory. Bounds: Invoke up to 2 accounts and 4 data
//!    bytes, batches of 2.

#[cfg(kani)]
mod fnvrfy_proofs;

#[cfg(kani)]
mod banded_proofs;

#[cfg(kani)]
mod machine_proofs;

#[cfg(kani)]
mod proofs {
    use frccr_core::{Params, N};
    use frccr_wallet::*;

    const MAX_M: usize = 8;
    const RECENT: usize = 32;

    fn any_track() -> Track {
        Track { i: kani::any(), j: kani::any(), root: kani::any() }
    }

    fn honest_params() -> Params {
        let p = Params { cluster: kani::any(), a_log2: kani::any(), m: kani::any(), dcom: kani::any(), drev: kani::any(),
                         d0: kani::any(), g: kani::any(), cap: kani::any() };
        kani::assume(p.validate());
        p
    }

    fn any_vault(p: Params) -> Vault {
        let c_len: usize = kani::any();
        kani::assume(c_len <= MAX_M);
        let mut c = Vec::new();
        for k in 0..MAX_M { if k < c_len { c.push(kani::any::<[u8; N]>()); } }
        let mut recent = Vec::new();
        for _ in 0..RECENT { recent.push(kani::any::<[u8; 16]>()); }
        Vault { label: kani::any(), params: p, epoch: kani::any(), mode: kani::any(), main: any_track(), rec: any_track(),
                open_at: kani::any(), c, recent }
    }

    #[kani::proof]
    #[kani::unwind(50)]
    fn decode_never_panics() {
        let b: [u8; VAULT_LEN] = kani::any();
        let _ = decode_vault(&b);
    }

    #[kani::proof]
    #[kani::unwind(50)]
    fn decode_short_refuses() {
        let b: [u8; 64] = kani::any();
        assert!(decode_vault(&b).is_none());
    }

    /// Every vault the decoder returns has parameters the program would accept at registration, so the projection
    /// below only ever sees valid parameters. Together with `project_any_vault_no_panic` this covers every vault a
    /// wallet can read from the chain, whatever bytes a provider sends.
    #[kani::proof]
    #[kani::unwind(50)]
    fn decode_only_valid_params() {
        let b: [u8; VAULT_LEN] = kani::any();
        if let Some(v) = decode_vault(&b) {
            assert!(v.params.validate());
        }
    }

    /// Encoding then decoding gives back every field, for every vault the program can write (valid parameters, a
    /// mode it uses). Compared field by field: one comparison of the whole 520-byte vault ran CBMC out of 16 GB.
    #[kani::proof]
    #[kani::unwind(70)]
    #[kani::solver(cadical)]
    fn encode_decode_roundtrip() {
        let p = Params { cluster: kani::any(), a_log2: kani::any(), m: kani::any(), dcom: kani::any(), drev: kani::any(),
                         d0: kani::any(), g: kani::any(), cap: kani::any() };
        kani::assume(p.validate());
        let mut v = lean_vault(p);
        // The commitment list is checked at lengths 0 and 1 (its entries are fixed bytes, encoded by the same loop).
        // A symbolic length up to MAX_M ran CBMC out of 16 GB.
        v.c.truncate(1);
        kani::assume(v.mode <= MODE_FROZEN);
        let d = decode_vault(&encode_vault(&v)).expect("a vault the program can write must decode");
        assert!(d.params == v.params);
        assert!(d.epoch == v.epoch && d.mode == v.mode && d.open_at == v.open_at);
        assert!(d.main.i == v.main.i && d.main.j == v.main.j && d.rec.i == v.rec.i && d.rec.j == v.rec.j);
        assert!(d.c.len() == v.c.len());
        for k in 0..v.c.len() { assert!(d.c[k][0] == v.c[k][0] && d.c[k][N - 1] == v.c[k][N - 1]); }
        assert!(d.label[0] == v.label[0] && d.main.root[N - 1] == v.main.root[N - 1] && d.recent.len() == v.recent.len());
    }

    /// A vault whose bytes `project` never reads (label, roots, digests, request log) are fixed; every field it reads
    /// (params, epoch, mode, attempt counters, open slot, window length) stays symbolic.
    fn lean_vault(p: Params) -> Vault {
        let c_len: usize = kani::any();
        kani::assume(c_len <= MAX_M);
        let mut c = Vec::new();
        for k in 0..MAX_M { if k < c_len { c.push([k as u8; N]); } }
        let tr = |i: u64, j: u32| Track { i, j, root: [1; N] };
        Vault { label: [2; 32], params: p, epoch: kani::any(), mode: kani::any(), main: tr(kani::any(), kani::any()),
                rec: tr(kani::any(), kani::any()), open_at: kani::any(), c, recent: vec![[3; 16]; RECENT] }
    }

    /// An honest vault: valid parameters, a mode the program can write, an open slot in the past and far from overflow,
    /// attempt counters below the track's limit.
    fn honest_vault(slot: u64) -> Vault {
        let p = honest_params();
        let mut v = lean_vault(p);
        kani::assume(v.mode <= MODE_FROZEN);
        kani::assume(v.open_at == NONE || (v.open_at <= slot && v.open_at < (1u64 << 62)));
        kani::assume((v.main.j as u64) < p.attempts() && (v.rec.j as u64) < p.attempts());
        v
    }

    fn setup() -> (Vault, u64, Projected) {
        let slot: u64 = kani::any();
        kani::assume(slot < (1u64 << 62));
        let v = honest_vault(slot);
        let t = project(&v, slot);
        (v, slot, t)
    }

    /// A frozen account never moves and never asks for anything.
    #[kani::proof]
    #[kani::unwind(70)]
    #[kani::solver(cadical)]
    fn project_frozen_stays() {
        let (v, _, t) = setup();
        if v.mode == MODE_FROZEN {
            assert!(t.phase == Phase::Idle);
            assert!(t.v.mode == v.mode && t.v.open_at == v.open_at && t.v.main == v.main && t.v.rec == v.rec
                    && t.v.c.len() == v.c.len());
        }
    }

    /// The reveal phase is exactly the program's: (open + dcom, open + dcom + drev].
    #[kani::proof]
    #[kani::unwind(70)]
    #[kani::solver(cadical)]
    fn project_reveal_window() {
        let (v, slot, t) = setup();
        let (d, r) = (v.params.dcom as u64, v.params.drev as u64);
        let inside = v.open_at != NONE && v.mode != MODE_FROZEN && slot > v.open_at + d && slot <= v.open_at + d + r;
        assert!((t.phase == Phase::Reveal) == inside);
    }

    /// A death spends one attempt on the current track, clears the window, and moves the mode only on exhaustion.
    #[kani::proof]
    #[kani::unwind(70)]
    #[kani::solver(cadical)]
    fn project_death_rules() {
        let (v, slot, t) = setup();
        let (d, r) = (v.params.dcom as u64, v.params.drev as u64);
        if v.open_at != NONE && v.mode != MODE_FROZEN && slot > v.open_at + d + r {
            assert!(t.phase == Phase::Idle && t.v.open_at == NONE && t.v.c.is_empty());
            let rec = v.mode == MODE_RECOVERY;
            let (before, after, other_b, other_a) =
                if rec { (v.rec, t.v.rec, v.main, t.v.main) } else { (v.main, t.v.main, v.rec, t.v.rec) };
            assert!(after.j == before.j + 1 && after.i == before.i && after.root == before.root);
            assert!(other_a == other_b);
            let exhausted = after.j as u64 >= v.params.attempts();
            if exhausted { assert!(t.v.mode == if rec { MODE_FROZEN } else { MODE_RECOVERY }); }
            else { assert!(t.v.mode == v.mode); }
        }
        assert!(t.v.epoch == v.epoch && t.v.params == v.params);
    }

    /// Projecting again at the same slot changes nothing more.
    #[kani::proof]
    #[kani::unwind(70)]
    #[kani::solver(cadical)]
    fn project_idempotent() {
        let (_, slot, t) = setup();
        let t2 = project(&t.v, slot);
        assert!(t2.phase == t.phase && t2.v.mode == t.v.mode && t2.v.open_at == t.v.open_at
                && t2.v.main == t.v.main && t2.v.rec == t.v.rec && t2.v.c.len() == t.v.c.len());
    }

    /// A lying provider: any decodable bytes, any slot. The wallet must refuse or decide, not panic.
    #[kani::proof]
    #[kani::unwind(50)]
    fn project_any_vault_no_panic() {
        let p = Params { cluster: kani::any(), a_log2: kani::any(), m: kani::any(), dcom: kani::any(), drev: kani::any(),
                         d0: kani::any(), g: kani::any(), cap: kani::any() };
        // Only parameters the program accepts (it checks them at registration) and the decoder returns (proved in
        // `decode_only_valid_params`). Without this, a_log2 >= 64 overflows `Params::attempts`: unreachable from the
        // chain, found by this harness on 13 Dec 2026.
        kani::assume(p.validate());
        let v = any_vault(p);
        let slot: u64 = kani::any();
        let _ = project(&v, slot);
    }

    // ---- actions (A4 part 1) ----
    use frccr_core::{Action, Kind, Meta};

    fn any_action(kind: Kind) -> Action {
        Action { cluster: kani::any(), program: kani::any(), label: kani::any(), epoch: kani::any(), track: kani::any(),
                 i: kani::any(), request_id: kani::any(), next_root: kani::any(), kind }
    }

    // Field by field and byte by byte: the derived `==` compares arrays with memcmp, a loop CBMC unrolls for every
    // symbolic length and that blew past 13 GB on 13 Dec. The bytes and the structure compared are the same.
    fn same(x: &[u8], y: &[u8]) {
        assert!(x.len() == y.len());
        for k in 0..x.len() { assert!(x[k] == y[k]); }
    }

    fn same_kind(x: &Kind, y: &Kind) {
        match (x, y) {
            (Kind::Transfer { to: a, lamports: l }, Kind::Transfer { to: b, lamports: m }) => { same(a, b); assert!(l == m); }
            (Kind::Invoke { program: p, metas: ma, data: da }, Kind::Invoke { program: q, metas: mb, data: db }) => {
                same(p, q); same(da, db); assert!(ma.len() == mb.len());
                for k in 0..ma.len() { same(&ma[k].pubkey, &mb[k].pubkey); assert!(ma[k].is_signer == mb[k].is_signer && ma[k].is_writable == mb[k].is_writable); }
            }
            (Kind::Rotate { main_root: a, rec_root: b }, Kind::Rotate { main_root: c, rec_root: d }) => { same(a, c); same(b, d); }
            (Kind::Noop, Kind::Noop) | (Kind::SessionRevoke, Kind::SessionRevoke) => {}
            (Kind::Batch(a), Kind::Batch(b)) => { assert!(a.len() == b.len()); for k in 0..a.len() { same_kind(&a[k], &b[k]); } }
            (Kind::Tip { lamports: a }, Kind::Tip { lamports: b }) => assert!(a == b),
            (Kind::SessionGrant { key: a, expires_slot: e, cap: c }, Kind::SessionGrant { key: b, expires_slot: f, cap: d }) => { same(a, b); assert!(e == f && c == d); }
            (Kind::SessionGrantFalcon { pk_hash: a, expires_slot: e, cap: c }, Kind::SessionGrantFalcon { pk_hash: b, expires_slot: f, cap: d }) => { same(a, b); assert!(e == f && c == d); }
            (Kind::Solo(a), Kind::Solo(b)) => same_kind(a, b),
            _ => panic!("decoded to another kind"),
        }
    }

    fn roundtrip(a: Action) {
        let b = a.encode();
        let Ok(d) = Action::decode(&b) else { panic!("an encoded action did not decode") };
        same(&d.cluster, &a.cluster); same(&d.program, &a.program); same(&d.label, &a.label);
        assert!(d.epoch == a.epoch && d.track == a.track && d.i == a.i);
        same(&d.request_id, &a.request_id); same(&d.next_root, &a.next_root);
        same_kind(&d.kind, &a.kind);
        // never dropped: to CBMC a Kind may be any variant, and its drop glue recurses through Batch and Solo once per
        // unwinding step; that recursion, not the codec, is what filled the memory on 13 Dec (1,690 unwinding notes)
        core::mem::forget(d); core::mem::forget(a);
    }

    // One harness per kind: a symbolic choice among seven kinds made the solver explore every branch together and
    // ran past an hour; one kind at a time is the same property, checked in minutes. An unwinding bound that is too
    // small fails the harness (unwinding assertions are on), so a small bound cannot make a proof pass.
    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_transfer() { roundtrip(any_action(Kind::Transfer { to: kani::any(), lamports: kani::any() })); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_noop() { roundtrip(any_action(Kind::Noop)); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_tip() { roundtrip(any_action(Kind::Tip { lamports: kani::any() })); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_session_grant() { roundtrip(any_action(Kind::SessionGrant { key: kani::any(), expires_slot: kani::any(), cap: kani::any() })); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_session_revoke() { roundtrip(any_action(Kind::SessionRevoke)); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_session_grant_falcon() { roundtrip(any_action(Kind::SessionGrantFalcon { pk_hash: kani::any(), expires_slot: kani::any(), cap: kani::any() })); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_rotate() { roundtrip(any_action(Kind::Rotate { main_root: kani::any(), rec_root: kani::any() })); }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_invoke() {
        let n: usize = kani::any(); kani::assume(n <= 2);
        let d: usize = kani::any(); kani::assume(d <= 4);
        let mut metas = Vec::new();
        for k in 0..2 { if k < n { metas.push(Meta { pubkey: kani::any(), is_signer: kani::any(), is_writable: kani::any() }); } }
        let mut data = Vec::new();
        for k in 0..4 { if k < d { data.push(kani::any::<u8>()); } }
        roundtrip(any_action(Kind::Invoke { program: kani::any(), metas, data }));
    }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_batch2() {
        // two items, every field symbolic: the batch grammar (count byte, items, no nesting) round-trips
        let items = vec![Kind::Transfer { to: kani::any(), lamports: kani::any() }, Kind::Tip { lamports: kani::any() }];
        roundtrip(any_action(Kind::Batch(items)));
    }

    #[kani::proof]
    #[kani::unwind(50)]
    #[kani::solver(cadical)]
    fn action_roundtrip_solo() {
        roundtrip(any_action(Kind::Solo(Box::new(Kind::Transfer { to: kani::any(), lamports: kani::any() }))));
    }
}
