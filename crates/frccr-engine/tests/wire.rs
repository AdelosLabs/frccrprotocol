//! The engine's transactions against an independent implementation: vectors from @solana/kit and client/frccr.mjs
//! (client/test/engine-vectors.mjs). Each message is decoded into its meaning (every account with its role, the
//! blockhash, each instruction's program, accounts and data) and the two meanings must be equal. Account order within
//! a role class is free on chain, and kit sorts it by a locale collation, so order is not compared.

use frccr_core::Params;
use frccr_engine::ix;
use frccr_engine::sol::{self, Ix, Meta, Pubkey};
use serde_json::Value;
use std::collections::BTreeMap;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|k| u8::from_str_radix(&s[k..k + 2], 16).expect("vector hex")).collect()
}
fn key(v: &Value) -> Pubkey { unhex(v.as_str().expect("hex string")).try_into().expect("32 bytes") }
fn arr<const K: usize>(v: &Value) -> [u8; K] { unhex(v.as_str().expect("hex string")).try_into().expect("length") }

#[derive(Debug, PartialEq, Eq)]
struct Meaning {
    payer: Pubkey,
    roles: BTreeMap<Pubkey, (bool, bool)>,
    blockhash: [u8; 32],
    ixs: Vec<(Pubkey, Vec<Pubkey>, Vec<u8>)>,
}

fn compact(b: &[u8], p: &mut usize) -> usize {
    let (mut v, mut shift) = (0usize, 0);
    loop {
        let x = b[*p];
        *p += 1;
        v |= ((x & 0x7f) as usize) << shift;
        if x & 0x80 == 0 { return v; }
        shift += 7;
    }
}

/// Decode a legacy message (Solana documentation, "Transactions": header, keys, blockhash, instructions).
fn meaning(b: &[u8]) -> Meaning {
    let (signers, ro_signed, ro_unsigned) = (b[0] as usize, b[1] as usize, b[2] as usize);
    let mut p = 3;
    let n = compact(b, &mut p);
    let keys: Vec<Pubkey> = (0..n).map(|k| b[p + 32 * k..p + 32 * k + 32].try_into().unwrap()).collect();
    p += 32 * n;
    let blockhash = b[p..p + 32].try_into().unwrap();
    p += 32;
    let roles = keys.iter().enumerate().map(|(k, key)| {
        let signer = k < signers;
        let writable = if signer { k < signers - ro_signed } else { k < n - ro_unsigned };
        (*key, (signer, writable))
    }).collect();
    let m = compact(b, &mut p);
    let ixs = (0..m).map(|_| {
        let prog = keys[b[p] as usize];
        p += 1;
        let na = compact(b, &mut p);
        let accts = (0..na).map(|k| keys[b[p + k] as usize]).collect();
        p += na;
        let nd = compact(b, &mut p);
        let data = b[p..p + nd].to_vec();
        p += nd;
        (prog, accts, data)
    }).collect();
    assert_eq!(p, b.len(), "trailing bytes");
    Meaning { payer: keys[0], roles, blockhash, ixs }
}

/// Decode a version 1 message (SIMD-0385), returning its meaning and its budget values in mask order.
fn meaning_v1(b: &[u8]) -> (Meaning, u32, Vec<u64>) {
    assert_eq!(b[0], 0x81, "version 1");
    let (signers, ro_signed, ro_unsigned) = (b[1] as usize, b[2] as usize, b[3] as usize);
    let mask = u32::from_le_bytes(b[4..8].try_into().unwrap());
    let blockhash: [u8; 32] = b[8..40].try_into().unwrap();
    let (n_ix, n) = (b[40] as usize, b[41] as usize);
    let mut p = 42;
    let keys: Vec<Pubkey> = (0..n).map(|k| b[p + 32 * k..p + 32 * k + 32].try_into().unwrap()).collect();
    p += 32 * n;
    let mut budget = vec![];
    if mask & 3 == 3 { budget.push(u64::from_le_bytes(b[p..p + 8].try_into().unwrap())); p += 8; }
    for bit in [4u32, 8, 16] {
        if mask & bit != 0 { budget.push(u32::from_le_bytes(b[p..p + 4].try_into().unwrap()) as u64); p += 4; }
    }
    let heads: Vec<(usize, usize, usize)> = (0..n_ix).map(|k| {
        let h = &b[p + 4 * k..p + 4 * k + 4];
        (h[0] as usize, h[1] as usize, u16::from_le_bytes([h[2], h[3]]) as usize)
    }).collect();
    p += 4 * n_ix;
    let ixs = heads.iter().map(|&(prog, na, nd)| {
        let accts = (0..na).map(|k| keys[b[p + k] as usize]).collect();
        p += na;
        let data = b[p..p + nd].to_vec();
        p += nd;
        (keys[prog], accts, data)
    }).collect();
    assert_eq!(p, b.len(), "trailing bytes");
    let roles = keys.iter().enumerate().map(|(k, key)| {
        let signer = k < signers;
        (*key, (signer, if signer { k < signers - ro_signed } else { k < n - ro_unsigned }))
    }).collect();
    (Meaning { payer: keys[0], roles, blockhash, ixs }, mask, budget)
}

fn ix_from(v: &Value) -> Ix {
    let accounts = v["accounts"].as_array().unwrap().iter().map(|a| {
        let r = a["role"].as_u64().unwrap(); // kit's AccountRole: bit 1 = signer, bit 0 = writable
        Meta { key: key(&a["key"]), signer: r & 2 != 0, writable: r & 1 != 0 }
    }).collect();
    Ix { program: key(&v["program"]), accounts, data: unhex(v["data"].as_str().unwrap()) }
}

fn vectors() -> Value { serde_json::from_str(include_str!("vectors/wire.json")).unwrap() }

#[test]
fn random_instruction_sets_mean_what_kit_compiles() {
    let v = vectors();
    let cases = v["generic"].as_array().unwrap();
    for (n, c) in cases.iter().enumerate() {
        let ixs: Vec<Ix> = c["ixs"].as_array().unwrap().iter().map(ix_from).collect();
        let ours = sol::message(&key(&c["payer"]), &ixs, &arr(&c["blockhash"])).unwrap();
        assert_eq!(meaning(&ours.bytes), meaning(&unhex(c["kit"].as_str().unwrap())), "case {n}");
    }
    assert_eq!(cases.len(), 400);
}

#[test]
fn frccr_instructions_match_the_javascript_client() {
    let v = vectors();
    let cases = v["frccr"].as_array().unwrap();
    let program = ix::program();
    for c in cases {
        let a = &c["args"];
        let (vault, payer, bh) = (key(&c["vault"]), key(&c["payer"]), arr::<32>(&c["blockhash"]));
        let (track, i, j) = (a["track"].as_u64().unwrap() as u8, a["i"].as_str().unwrap().parse::<u64>().unwrap(), a["j"].as_u64().unwrap() as u32);
        let (d, s, hd) = (arr::<48>(&a["d"]), arr::<48>(&a["s"]), arr::<48>(&a["hd"]));
        let path: Vec<[u8; 48]> = a["path"].as_array().unwrap().iter().map(arr::<48>).collect();
        let tau = unhex(a["tau"].as_str().unwrap());
        let votes: Vec<Pubkey> = a["votes"].as_array().unwrap().iter().map(key).collect();
        let remaining = vec![Meta::w(key(&a["to"])), Meta::r(key(&a["prog"])), Meta::w(key(&a["meta"])), Meta::r(frccr_core::INSTRUCTIONS_SYSVAR)];
        let pp = &a["params"];
        let params = Params { cluster: arr(&pp["cluster"]), a_log2: pp["a_log2"].as_u64().unwrap() as u8, m: pp["m"].as_u64().unwrap() as u8,
            dcom: pp["dcom"].as_u64().unwrap() as u32, drev: pp["drev"].as_u64().unwrap() as u32, d0: pp["d0"].as_u64().unwrap(),
            g: pp["g"].as_u64().unwrap() as u32, cap: pp["cap"].as_u64().unwrap() as u8 };
        let label: [u8; 32] = arr(&c["label"]);
        assert_eq!(ix::vault_address(&program, &label).unwrap(), vault);
        let ixs = match c["name"].as_str().unwrap() {
            "register" => vec![ix::register(&program, &vault, &payer, &label, &params, &d, &s)],
            "commit_sealed" => vec![ix::commit(&program, &vault, &payer, track, i, j, &d), ix::commit(&program, &vault, &payer, track, i, j, &s)],
            "reveal" => vec![ix::reveal(&program, &vault, track, i, j, &s, &hd, &path, &tau, &remaining, &votes).unwrap()],
            "reveal_pipelined" => vec![ix::reveal(&program, &vault, track, i, j, &s, &hd, &path, &tau, &remaining[..1], &votes).unwrap(),
                                       ix::commit(&program, &vault, &payer, track, i + 1, 0, &d)],
            "migrate" => vec![ix::migrate(&program, &vault, &payer)],
            other => panic!("unknown case {other}"),
        };
        let ours = sol::message(&payer, &ixs, &bh).unwrap();
        assert_eq!(meaning(&ours.bytes), meaning(&unhex(c["kit"].as_str().unwrap())), "case {}", c["name"]);
    }
    assert_eq!(cases.len(), 200);
}

#[test]
fn vault_addresses_match() {
    let v = vectors();
    for c in v["pda"].as_array().unwrap() {
        assert_eq!(ix::vault_address(&ix::program(), &arr(&c["label"])).unwrap(), key(&c["vault"]));
    }
}

#[test]
fn signatures_verify_and_a_missing_signer_is_refused() {
    use ed25519_dalek::{Signature, SigningKey, Verifier};
    let payer = SigningKey::from_bytes(&[7; 32]);
    let other = SigningKey::from_bytes(&[9; 32]);
    let ixs = vec![Ix { program: [5; 32], accounts: vec![Meta::ws(other.verifying_key().to_bytes()), Meta::w([6; 32])], data: vec![1, 2, 3] }];
    let (tx, first) = sol::transaction(&[&payer, &other], &ixs, &[1; 32]).unwrap();
    assert_eq!(tx[0], 2, "two signatures");
    let msg = &tx[1 + 128..];
    payer.verifying_key().verify(msg, &Signature::from_bytes(&first)).unwrap();
    let second: [u8; 64] = tx[65..129].try_into().unwrap();
    other.verifying_key().verify(msg, &Signature::from_bytes(&second)).unwrap();
    assert!(sol::transaction(&[&payer], &ixs, &[1; 32]).is_err(), "a signer is missing");
}

#[test]
fn a_program_that_is_written_to_is_refused() {
    let ixs = vec![Ix { program: [5; 32], accounts: vec![Meta::w([5; 32])], data: vec![] }];
    assert!(sol::message(&[1; 32], &ixs, &[0; 32]).is_err());
}

#[test]
fn oversized_transactions_are_refused_before_sending() {
    let payer = ed25519_dalek::SigningKey::from_bytes(&[7; 32]);
    let ixs = vec![Ix { program: [5; 32], accounts: vec![], data: vec![0; sol::PACKET_DATA_SIZE] }];
    assert!(sol::transaction(&[&payer], &ixs, &[0; 32]).is_err());
}

#[test]
fn remaining_accounts_follow_the_program_order() {
    use frccr_core::{Kind, Meta as M};
    let payer = [1; 32];
    let inv = Kind::Invoke { program: [2; 32], metas: vec![M { pubkey: [3; 32], is_signer: true, is_writable: true }], data: vec![] };
    let k = Kind::Solo(Box::new(Kind::Batch(vec![Kind::Transfer { to: [4; 32], lamports: 1 }, Kind::Tip { lamports: 1 }, inv])));
    let want = vec![Meta::w([4; 32]), Meta::w(payer), Meta::r([2; 32]), Meta::w([3; 32]), Meta::r(frccr_core::INSTRUCTIONS_SYSVAR)];
    assert_eq!(ix::remaining(&k, &payer), want, "an invoked account never signs: only the vault's PDA does");
}

#[test]
fn version_1_messages_mean_what_kit_compiles() {
    let v = vectors();
    let cases = v["v1"].as_array().unwrap();
    for (n, c) in cases.iter().enumerate() {
        let ixs: Vec<Ix> = c["ixs"].as_array().unwrap().iter().map(ix_from).collect();
        let b = &c["budget"];
        let budget = sol::Budget {
            priority_fee_lamports: b["fee"].as_str().map(|x| x.parse().unwrap()),
            compute_units: b["cu"].as_u64().map(|x| x as u32),
            loaded_data: b["loaded"].as_u64().map(|x| x as u32),
            heap: b["heap"].as_u64().map(|x| x as u32),
        };
        let ours = sol::message_v1(&key(&c["payer"]), &ixs, &arr(&c["blockhash"]), &budget).unwrap();
        assert_eq!(meaning_v1(&ours.bytes), meaning_v1(&unhex(c["kit"].as_str().unwrap())), "case {n}");
    }
    assert_eq!(cases.len(), 200);
}

#[test]
fn the_falcon_session_transfer_matches_the_javascript_client() {
    let c = &vectors()["falcon"];
    let ix = ix::session_transfer_falcon(&ix::program(), &key(&c["vault"]), &key(&c["to"]), c["lamports"].as_str().unwrap().parse().unwrap(),
        c["seq"].as_str().unwrap().parse().unwrap(), &unhex(c["pk"].as_str().unwrap()), &unhex(c["sig"].as_str().unwrap())).unwrap();
    let budget = sol::Budget { compute_units: Some(1_400_000), loaded_data: Some(1_000_000), ..Default::default() };
    let ours = sol::message_v1(&key(&c["payer"]), &[ix], &arr(&c["blockhash"]), &budget).unwrap();
    assert_eq!(meaning_v1(&ours.bytes), meaning_v1(&unhex(c["kit"].as_str().unwrap())));
}

#[test]
fn a_version_1_transaction_is_the_message_then_its_signatures() {
    use ed25519_dalek::{Signature, Verifier};
    let payer = ed25519_dalek::SigningKey::from_bytes(&[7; 32]);
    let ixs = vec![Ix { program: [5; 32], accounts: vec![Meta::w([6; 32])], data: vec![0; 1700] }];
    let budget = sol::Budget { compute_units: Some(1_400_000), ..Default::default() };
    let (tx, sig) = sol::transaction_v1(&[&payer], &ixs, &[1; 32], &budget).unwrap();
    assert!(tx.len() > sol::PACKET_DATA_SIZE, "larger than any legacy transaction");
    let (msg, tail) = tx.split_at(tx.len() - 64);
    assert_eq!(tail, &sig[..]);
    payer.verifying_key().verify(msg, &Signature::from_bytes(&sig)).unwrap();
    let big = vec![Ix { program: [5; 32], accounts: vec![], data: vec![0; sol::V1_SIZE] }];
    assert!(sol::transaction_v1(&[&payer], &big, &[1; 32], &budget).is_err());
}
