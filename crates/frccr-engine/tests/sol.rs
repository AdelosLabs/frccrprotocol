//! Edges of the Solana layer that the vectors do not reach. Each test here was written for a mutant that survived
//! the rest of the suite (cargo mutants, 13 December 2026).

use frccr_engine::sol::{self, Ix, Meta};

#[test]
fn addresses_round_trip_through_base58() {
    // the system program is 32 zero bytes; base58 writes each leading zero byte as "1"
    assert_eq!(sol::b58(&sol::SYSTEM), "11111111111111111111111111111111");
    let p = frccr_engine::ix::program();
    assert_eq!(sol::b58(&p), frccr_engine::ix::PROGRAM_ID);
    assert_eq!(sol::pubkey(&sol::b58(&p)).unwrap(), p);
    assert!(sol::pubkey("1111").is_err(), "too short");
    assert!(sol::pubkey("0OIl").is_err(), "not base58");
}

/// The size limit is inclusive: exactly 1,232 bytes is a legal transaction, one more is not.
#[test]
fn the_size_limit_is_exactly_1232_bytes() {
    let payer = ed25519_dalek::SigningKey::from_bytes(&[7; 32]);
    let build = |n: usize| sol::transaction(&[&payer], &[Ix { program: [5; 32], accounts: vec![], data: vec![0; n] }], &[0; 32]);
    let base = build(0).unwrap().0.len(); // overhead with empty data; the data length's compact-u16 grows at 128
    let fits = sol::PACKET_DATA_SIZE - base - 1; // one more byte of length prefix once data passes 127
    assert_eq!(build(fits).unwrap().0.len(), sol::PACKET_DATA_SIZE);
    assert!(build(fits + 1).is_err());
}

fn keypair_json(seed: [u8; 32], public: [u8; 32]) -> String {
    let all: Vec<u8> = seed.iter().chain(public.iter()).copied().collect();
    serde_json::to_string(&all).unwrap()
}

#[test]
fn keypair_files_are_parsed_not_trusted() {
    let dir = std::env::temp_dir().join(format!("frccr-engine-kp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let sk = ed25519_dalek::SigningKey::from_bytes(&[3; 32]);
    let public = sk.verifying_key().to_bytes();

    std::fs::write(path("good.json"), keypair_json([3; 32], public)).unwrap();
    assert_eq!(sol::keypair_file(&path("good.json")).unwrap().verifying_key().to_bytes(), public);

    std::fs::write(path("swapped.json"), keypair_json([3; 32], [9; 32])).unwrap();
    assert!(sol::keypair_file(&path("swapped.json")).is_err(), "the public half must match the seed");

    std::fs::write(path("short.json"), "[1,2,3]").unwrap();
    assert!(sol::keypair_file(&path("short.json")).is_err());
    std::fs::write(path("text.json"), "not json").unwrap();
    let e = sol::keypair_file(&path("text.json")).unwrap_err();
    assert!(!e.contains("not json"), "an error never repeats the file's content");
    assert!(sol::keypair_file(&path("missing.json")).is_err());
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Filler digests and request ids must be unpredictable. Two draws of 48 bytes agree with probability 2^-384, so a
/// constant or repeating source fails this, and a working one never does.
#[test]
fn random_bytes_are_not_constant() {
    let (a, b): ([u8; 48], [u8; 48]) = (sol::random(), sol::random());
    assert_ne!(a, b);
    assert_ne!(a, [0; 48]);
    assert_ne!(a, [1; 48]);
}

#[test]
fn compact_lengths_cross_the_one_byte_boundary() {
    // a data length of 127 takes one length byte, 128 takes two (0x80 0x01)
    let payer = [1; 32];
    for (n, prefix) in [(127usize, vec![0x7f]), (128, vec![0x80, 0x01]), (300, vec![0xac, 0x02])] {
        let m = sol::message(&payer, &[Ix { program: [5; 32], accounts: vec![Meta::w([6; 32])], data: vec![0xee; n] }], &[0; 32]).unwrap();
        let at = m.bytes.len() - n - prefix.len();
        assert_eq!(&m.bytes[at..at + prefix.len()], &prefix[..], "length {n}");
    }
}

#[test]
fn a_version_1_transaction_of_exactly_4096_bytes_is_accepted_and_one_more_is_not() {
    let payer = ed25519_dalek::SigningKey::from_bytes(&[9; 32]);
    let budget = sol::Budget { compute_units: Some(1_400_000), ..Default::default() };
    let build = |n: usize| {
        let ixs = vec![sol::Ix { program: [5; 32], accounts: vec![sol::Meta::w([6; 32])], data: vec![1; n] }];
        sol::transaction_v1(&[&payer], &ixs, &[2; 32], &budget)
    };
    // version 1 counts are fixed width, so the size grows exactly one byte per byte of data
    let base = build(0).unwrap().0.len();
    let fits = sol::V1_SIZE - base;
    assert_eq!(build(fits).unwrap().0.len(), sol::V1_SIZE);
    assert!(build(fits + 1).is_err());
}

#[test]
fn poke_names_only_the_vault_and_carries_only_its_discriminator() {
    use sha2::{Digest, Sha256};
    let ix = frccr_engine::ix::poke(&[1; 32], &[2; 32]);
    assert_eq!(ix.program, [1; 32]);
    assert_eq!(ix.accounts, vec![sol::Meta::w([2; 32])]);
    assert_eq!(ix.data, Sha256::digest(b"global:poke")[..8].to_vec());
}
