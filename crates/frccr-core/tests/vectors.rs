//! Shared test vectors: `vectors/frccr-v2.json` is the contract between this crate, the JavaScript wallet and any
//! other implementation. This test checks the crate against the file; `FRCCR_WRITE_VECTORS=1 cargo test` rewrites it.
//!
//! The file has four parts, after Valsorda's vectors for ML-KEM:
//!   intermediate  every step of one action, so a mismatch names the first step that differs;
//!   accumulated   256 varied cases folded into one digest, so a small file covers many inputs;
//!   trap          a Merkle path with one bit flipped in its last byte, which a compare that stops early accepts;
//!   negative      action encodings the decoder must refuse, each with the error it must give.

use frccr_core::*;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors/frccr-v2.json");

fn hx(x: &[u8]) -> String { x.iter().map(|b| format!("{b:02x}")).collect() }

fn params() -> Params { Params { cluster: [0x22; 32], a_log2: 2, m: 2, dcom: 3, drev: 6, d0: 5000, g: 2, cap: 3 } }

fn ctx(p: &Params, key: &Key, j: u32) -> Ctx {
    Ctx { params_hash: p.hash(), cluster: p.cluster, program: [0x33; 32], label: label(key), epoch: 0, track: TRACK_MAIN, i: 0, j }
}

fn action(p: &Params, key: &Key, kind: Kind) -> Action {
    Action { cluster: p.cluster, program: [0x33; 32], label: label(key), epoch: 0, track: TRACK_MAIN, i: 0,
        request_id: [0x44; 16], next_root: [0x55; N], kind }
}

/// One fully worked action: key, context, secret, head, leaf, tree, path, encoding, commitment.
fn intermediate() -> Vec<(&'static str, String)> {
    let key = [0x11u8; KEY_LEN];
    let p = params();
    let c = ctx(&p, &key, 1);
    let s = secret(&key, &c);
    let hd = head(&c, &s);
    let lv = build_tree(&key, &Ctx { j: 0, ..c }, p.a_log2);
    let act = action(&p, &key, Kind::Transfer { to: [0x66; 32], lamports: 123_456_789 }).encode();
    let (sm, sr) = seed_keys(&[0x77; 32]);
    let pa = path(&lv, 1);
    vec![
        ("key", hx(&key)),
        ("h_empty", hx(&h(b"t\0", &[]))),
        ("params_hash", hx(&p.hash())),
        ("label", hx(&label(&key))),
        ("ctx_j1", hx(&c.encode())),
        ("secret_j1", hx(&s)),
        ("head_j1", hx(&hd)),
        ("leaf_j1", hx(&leaf(&c, &hd))),
        ("path_j1_0", hx(&pa[0])),
        ("path_j1_1", hx(&pa[1])),
        ("root", hx(&root(&lv))),
        ("action", hx(&act)),
        ("commit_j1", hx(&commitment(&c, &act, &s))),
        ("seed", hx(&[0x77; 32])),
        ("seed_key_main", hx(&sm)),
        ("seed_key_recovery", hx(&sr)),
    ]
}

/// 256 cases with varied keys, attempts, contexts, actions and tree sizes, folded into one digest.
fn accumulated() -> String {
    let mut acc = [0u8; N];
    for n in 0u32..256 {
        let a = h(b"frccr.vectors.key\0", &[&n.to_le_bytes(), &[0]]);
        let b = h(b"frccr.vectors.key\0", &[&n.to_le_bytes(), &[1]]);
        let mut key = [0u8; KEY_LEN];
        key[..N].copy_from_slice(&a);
        key[N..].copy_from_slice(&b[..KEY_LEN - N]);
        let p = Params { cluster: [n as u8; 32], a_log2: 1 + (n % 4) as u8, ..params() };
        let j = n % (1 << p.a_log2);
        let c = Ctx { epoch: n / 7, track: (n % 2) as u8, i: n as u64 * 3, ..ctx(&p, &key, j) };
        let s = secret(&key, &c);
        let lv = build_tree(&key, &Ctx { j: 0, ..c }, p.a_log2);
        let kind = match n % 3 {
            0 => Kind::Transfer { to: [n as u8 ^ 0x5a; 32], lamports: n as u64 * 1_000_003 },
            1 => Kind::Noop,
            _ => Kind::Batch(vec![Kind::Transfer { to: [0x66; 32], lamports: n as u64 }, Kind::Tip { lamports: 5_000 }]),
        };
        let act = Action { epoch: c.epoch, track: c.track, i: c.i, ..action(&p, &key, kind) }.encode();
        let hd = head(&c, &s);
        assert_eq!(root_from_path(&c, &hd, &path(&lv, j)), root(&lv), "case {n}: the honest path must prove the root");
        acc = h(b"frccr.vectors.acc\0", &[&acc, &label(&key), &s, &hd, &root(&lv), &act, &commitment(&c, &act, &s)]);
    }
    hx(&acc)
}

/// The honest path for attempt 1 with one bit flipped in the last byte of its last node, and the root it proves.
fn trap() -> (String, String, String) {
    let key = [0x11u8; KEY_LEN];
    let p = params();
    let c = ctx(&p, &key, 1);
    let lv = build_tree(&key, &Ctx { j: 0, ..c }, p.a_log2);
    let hd = head(&c, &secret(&key, &c));
    let mut bad = path(&lv, 1);
    let last = bad.len() - 1;
    bad[last][N - 1] ^= 1;
    let got = root_from_path(&c, &hd, &bad);
    assert_ne!(got, root(&lv), "a path with one flipped bit must not prove the root");
    (hx(&bad[0]), hx(&bad[last]), hx(&got))
}

/// Encodings the decoder must refuse, and the error each must give.
fn negative() -> Vec<(&'static str, String, DecodeError)> {
    let key = [0x11u8; KEY_LEN];
    let good = action(&params(), &key, Kind::Noop).encode();
    let mut bad_tag = good.clone();
    bad_tag[0] ^= 1;
    let mut trailing = good.clone();
    trailing.push(0);
    let mut bad_kind = good.clone();
    *bad_kind.last_mut().unwrap() = 0xee;
    vec![
        ("short", hx(&good[..good.len() - 1]), DecodeError::Short),
        ("bad_tag", hx(&bad_tag), DecodeError::Tag),
        ("trailing", hx(&trailing), DecodeError::Trailing),
        ("bad_kind", hx(&bad_kind), DecodeError::Kind),
        ("too_long", hx(&[0u8; MAX_ACTION_BYTES + 1]), DecodeError::TooLong),
    ]
}

fn render() -> String {
    let mut o = String::from("{\n  \"suite\": \"frccr.v2\",\n  \"key_len\": 64,\n  \"intermediate\": {\n");
    let iv = intermediate();
    for (k, (name, v)) in iv.iter().enumerate() {
        o += &format!("    \"{name}\": \"{v}\"{}\n", if k + 1 < iv.len() { "," } else { "" });
    }
    o += &format!("  }},\n  \"accumulated_256\": \"{}\",\n", accumulated());
    let (p0, p1, got) = trap();
    o += &format!("  \"trap\": {{ \"j\": 1, \"path_0\": \"{p0}\", \"path_1_flipped\": \"{p1}\", \"proves\": \"{got}\" }},\n");
    o += "  \"negative\": [\n";
    let ng = negative();
    for (k, (name, v, e)) in ng.iter().enumerate() {
        o += &format!("    {{ \"name\": \"{name}\", \"action\": \"{v}\", \"error\": \"{e:?}\" }}{}\n", if k + 1 < ng.len() { "," } else { "" });
    }
    o + "  ]\n}\n"
}

#[test]
fn vectors_match_the_shared_file() {
    let now = render();
    if std::env::var("FRCCR_WRITE_VECTORS").is_ok() {
        std::fs::write(FILE, &now).unwrap();
        return;
    }
    let file = std::fs::read_to_string(FILE).expect("vectors/frccr-v2.json is missing: run with FRCCR_WRITE_VECTORS=1");
    assert_eq!(file, now, "this crate no longer reproduces vectors/frccr-v2.json");
}

#[test]
fn negative_vectors_are_refused_with_their_error() {
    for (name, v, want) in negative() {
        let bytes: Vec<u8> = (0..v.len()).step_by(2).map(|i| u8::from_str_radix(&v[i..i + 2], 16).unwrap()).collect();
        assert_eq!(Action::decode(&bytes).err(), Some(want), "{name}");
    }
}
