//! Shared Falcon session vectors: `vectors/falcon-v3.json` fixes the bytes of the Falcon session format (key
//! derivation, prepared key, granted hash, signed message, a signature) for this crate, the WebAssembly wallet
//! (client/test/falcon-vectors.mjs) and any other implementation. This test checks the crate and the verifier the
//! programs run against the file; `FRCCR_WRITE_VECTORS=1 cargo test -p frccr-falcon --test vectors` rewrites it.
//!
//! negative: cases the program's verifier must refuse, including a trap, one bit flipped in the signature's last
//! byte, which a verifier that stops reading early would accept.

use frccr_core as fr;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors/falcon-v3.json");

fn hx(x: &[u8]) -> String { x.iter().map(|b| format!("{b:02x}")).collect() }

fn un(h: &str) -> Vec<u8> { (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap()).collect() }

fn verifies(prepared: &[u8], sig: &[u8], msg: &[u8]) -> bool {
    frccr_fnvrfy::Prepared::from_bytes(prepared).is_some_and(|k| frccr_fnvrfy::verify(&k, sig, msg))
}

fn render() -> String {
    let key = [0x11u8; fr::KEY_LEN];
    let label = [0x22u8; 32];
    let seed = frccr_falcon::seed(&key, &label, 3, 5);
    let (sk, pk) = frccr_falcon::keypair(&seed);
    let prepared = frccr_falcon::prepare(&pk).expect("a generated key decodes");
    let key_hash = fr::falcon_key_hash(&prepared);
    let (program, to, seq, lamports) = ([0x33u8; 32], [0x66u8; 32], 7u64, 123_456_789u64);
    let msg = fr::falcon_session_msg(&program, &label, 3, seq, &to, lamports);
    let sig = frccr_falcon::sign(&sk, &msg, &[0x77; 32]).expect("signs");
    assert!(frccr_falcon::verify(&pk, &sig, &msg) && verifies(&prepared, &sig, &msg));

    // refusals: each must be false for fn-dsa on the public key and for the prepared-key verifier
    let mut trap = sig.clone();
    *trap.last_mut().unwrap() ^= 1;
    let other_amount = fr::falcon_session_msg(&program, &label, 3, seq, &to, lamports + 1);
    let next_seq = fr::falcon_session_msg(&program, &label, 3, seq + 1, &to, lamports);
    let mut bent = prepared.clone();
    bent[5] ^= 1;
    let negative: Vec<(&str, String, String, String)> = vec![
        ("trap: last signature bit flipped", hx(&prepared), hx(&trap), hx(&msg)),
        ("a relayer changes the amount", hx(&prepared), hx(&sig), hx(&other_amount)),
        ("the signature replayed under the next counter", hx(&prepared), hx(&sig), hx(&next_seq)),
    ];
    for (name, p, s, m) in &negative {
        assert!(!verifies(&un(p), &un(s), &un(m)), "{name}");
        assert!(!frccr_falcon::verify(&pk, &un(s), &un(m)), "{name}");
    }
    // a prepared key one bit off is not the granted one
    assert_ne!(fr::falcon_key_hash(&bent), key_hash);

    let mut o = String::from("{\n  \"about\": \"FR-CCR Falcon-512 session format v3: crates/frccr-falcon/tests/vectors.rs writes and checks this file\",\n");
    o += "  \"inputs\": { \"key\": \"11 x 64\", \"label\": \"22 x 32\", \"epoch\": 3, \"n\": 5, \"program\": \"33 x 32\", \"to\": \"66 x 32\", \"seq\": 7, \"lamports\": 123456789, \"rnd\": \"77 x 32\" },\n";
    for (k, v) in [("seed", hx(&seed)), ("pk", hx(&pk)), ("prepared", hx(&prepared)), ("key_hash", hx(&key_hash)),
                   ("msg", hx(&msg)), ("sig", hx(&sig)), ("bent_prepared_key_hash", hx(&fr::falcon_key_hash(&bent)))] {
        o += &format!("  \"{k}\": \"{v}\",\n");
    }
    o += "  \"negative\": [\n";
    let n = negative.len();
    for (i, (name, p, s, m)) in negative.iter().enumerate() {
        o += &format!("    {{ \"name\": \"{name}\", \"prepared\": \"{p}\", \"sig\": \"{s}\", \"msg\": \"{m}\" }}{}\n", if i + 1 < n { "," } else { "" });
    }
    o += "  ]\n}\n";
    o
}

#[test]
fn falcon_vectors_match_the_shared_file() {
    let now = render();
    if std::env::var("FRCCR_WRITE_VECTORS").is_ok() {
        std::fs::write(FILE, &now).unwrap();
        return;
    }
    let file = std::fs::read_to_string(FILE).expect("vectors/falcon-v3.json is missing: run with FRCCR_WRITE_VECTORS=1");
    assert_eq!(file, now, "this crate no longer reproduces vectors/falcon-v3.json");
}
