//! `vectors/banded-v1.json` is written by the independent JavaScript implementation (client/test/banded-vectors.mjs).
//! This crate must reproduce every root and path in it byte for byte, and accept exactly those paths.

use frccr_core::*;
use serde_json::Value;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors/banded-v1.json");

fn unhex<const L: usize>(v: &Value) -> [u8; L] {
    let s = v.as_str().expect("a hex string");
    assert_eq!(s.len(), 2 * L, "hex of the wrong length");
    let mut o = [0u8; L];
    for (i, b) in o.iter_mut().enumerate() { *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex"); }
    o
}

#[test]
fn banded_vectors_match_the_independent_js() {
    let f: Value = serde_json::from_str(&std::fs::read_to_string(FILE).expect("vectors/banded-v1.json")).expect("json");
    let key: Key = unhex::<KEY_LEN>(&f["key"]);
    let program: [u8; 32] = unhex(&f["program"]);
    let mut checked = 0;
    for case in f["cases"].as_array().expect("cases") {
        let a = u8::try_from(case["a_log2"].as_u64().expect("a_log2")).expect("u8");
        // the JS side derives the cluster as the first 32 bytes of H("solana-vectors") with no parts
        let cluster: [u8; 32] = h(b"solana-vectors\0", &[])[..32].try_into().expect("32 bytes");
        let p = Params { cluster, a_log2: a, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 };
        assert_eq!(p.hash(), unhex::<N>(&case["params_hash"]), "params hash for a_log2 {a:#x}");
        assert!(p.validate() && p.banded());
        let base = Ctx { params_hash: p.hash(), cluster: p.cluster, program, label: label(&key), epoch: 3, track: TRACK_MAIN, i: 7, j: 0 };
        let tree = CellTree::build(&key, &base, &p).expect("tree");
        let root = unhex::<N>(&case["root"]);
        assert_eq!(tree.root(), Some(root), "root for a_log2 {a:#x}");
        for at in case["attempts"].as_array().expect("attempts") {
            let j = u32::try_from(at["j"].as_u64().expect("j")).expect("u32");
            let c = Ctx { j, ..base };
            let hd = unhex::<N>(&at["head"]);
            assert_eq!(head(&c, &secret(&key, &c)), hd);
            let path: Vec<Digest> = at["path"].as_array().expect("path").iter().map(unhex::<N>).collect();
            assert_eq!(tree.path(j).as_deref(), Some(&path[..]), "path for a_log2 {a:#x} j {j}");
            assert_eq!(proved_root(&p, &c, &hd, &path), Some(root));
            assert_eq!(proved_root(&p, &c, &hd, &path[..path.len() - 1]), None);
            checked += 1;
        }
    }
    assert_eq!(checked, 18, "every attempt in the file was checked");
}
