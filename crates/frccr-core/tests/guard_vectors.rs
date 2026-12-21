//! `vectors/guard-v1.json` is written by the independent JavaScript implementation (client/test/guard-vectors.mjs).
//! The guard's hash chains, held-action digest and Winternitz quick pay here must reproduce it byte for byte, and the
//! Winternitz signature in it must verify under the leaf it names.

use frccr_core::guard::{self, wots};
use serde_json::Value;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors/guard-v1.json");

fn unhex(v: &Value) -> Vec<u8> {
    let s = v.as_str().expect("a hex string");
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}
fn arr<const L: usize>(v: &Value) -> [u8; L] { unhex(v).try_into().expect("length") }
fn num<T: TryFrom<u64>>(v: &Value) -> T where T::Error: std::fmt::Debug { T::try_from(v.as_u64().expect("a number")).expect("range") }

#[test]
fn guard_vectors_match_the_independent_js() {
    let f: Value = serde_json::from_str(&std::fs::read_to_string(FILE).expect("vectors/guard-v1.json")).expect("json");

    let c = &f["chain"];
    let seed: [u8; 48] = arr(&c["seed"]);
    assert_eq!(guard::chain_step(&seed), arr::<48>(&c["step"]));
    assert_eq!(guard::chain_tip(&seed), arr::<48>(&c["tip"]));
    assert_eq!(guard::chain_credential(&seed, 0), Some(arr::<48>(&c["credential_0"])));
    assert_eq!(guard::chain_credential(&seed, 5), Some(arr::<48>(&c["credential_5"])));
    // one step up from the first credential is the tip, which is what the program checks
    assert_eq!(guard::chain_step(&arr::<48>(&c["credential_0"])), arr::<48>(&c["tip"]));

    let h = &f["held"];
    assert_eq!(guard::held_digest(&unhex(&h["action"])), arr::<48>(&h["digest"]));

    let w = &f["wots"];
    let (key, label, program, to) = (unhex(&w["key"]), arr::<32>(&w["label"]), arr::<32>(&w["program"]), arr::<32>(&w["to"]));
    let (epoch, track, cell, leaf): (u32, u8, u64, u32) = (num(&w["epoch"]), num(&w["track"]), num(&w["cell"]), num(&w["leaf"]));
    let (seq, lamports): (u64, u64) = (num(&w["seq"]), num(&w["lamports"]));
    let ws = wots::seed(&key, &label, epoch, track, cell);
    assert_eq!(ws, arr::<32>(&w["seed"]), "seed");
    let lh = wots::leaf(&ws, &label, epoch, leaf);
    assert_eq!(lh, arr::<32>(&w["leaf_hash"]), "leaf");
    let m = guard::wots_msg(&program, &label, epoch, seq, &to, lamports);
    assert_eq!(m, arr::<32>(&w["msg"]), "message");
    let sig = unhex(&w["sig"]);
    assert_eq!(wots::sign(&ws, &label, epoch, leaf, &m), sig, "signature");
    // and it verifies: a tree whose leaf `leaf` is this one, the rest stand-ins
    let leaves: Vec<[u8; 32]> = (0..1u32 << guard::WOTS_HEIGHT)
        .map(|l| if l == leaf { lh } else { guard::keccak(&[b"stand-in", &l.to_le_bytes()]) }).collect();
    let tree = wots::tree_from_leaves(leaves);
    let root = wots::root(&tree);
    assert!(guard::wots_verify(&root, &label, epoch, leaf, &m, &sig, &wots::path(&tree, leaf)));
    let mut bad = sig.clone(); bad[100] ^= 1;
    assert!(!guard::wots_verify(&root, &label, epoch, leaf, &m, &bad, &wots::path(&tree, leaf)));
}
