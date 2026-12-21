//! Swaps through Jupiter, as one FR-CCR action. Jupiter quotes a route and returns its swap instruction for the
//! account's PDA as the only signer; the engine wraps it so that the account's hash-only key commits to exactly that
//! route and the reveal fails unless the outcome is inside the quote:
//!
//! - SOL in: Transfer the lamports into the account's wrapped-SOL token account, SyncNative, the swap, then close the
//!   wrapped-SOL account back into the account. Jupiter's own wrap and setup steps are not used: they pay through
//!   the System program, which refuses a payer that carries data, so the token accounts are created beforehand by
//!   the fee payer (`tokens::create_ata`).
//! - Token in: the swap, then (for SOL out) close the wrapped-SOL account back into the account.
//! - The whole batch is Bound: the account loses at most the amount in (SOL in) or exactly it (token in), and the
//!   output account gains at least Jupiter's `otherAmountThreshold` (the quote less its slippage).
//!
//! The quote and route come over HTTP through a `Fetch` the host chooses, so the host decides which network path
//! carries them. No fee is added here.
//!
//! Size: a direct route of about 25 accounts makes an action of about 1.3 kB, and its whole reveal (a 16-digest path,
//! three vote witnesses, every account inline) about 3.1 kB, inside today's 4,096-byte transactions. A route whose
//! reveal would not fit is refused with `TooLarge` before anything is committed, so no attempt is spent on it.

use crate::sol::{pubkey, Pubkey};
use crate::tokens;
use frccr_core as fr;
use serde_json::{json, Value};

pub const WSOL: &str = "So11111111111111111111111111111111111111112";
pub const API: &str = "https://lite-api.jup.ag/swap/v1";

/// HTTP for the host to provide: GET when `body` is None, else POST JSON. Returns the reply body.
pub type Fetch<'a> = &'a dyn Fn(&str, Option<&[u8]>) -> Result<Vec<u8>, String>;

#[derive(Debug, PartialEq, Eq)]
pub enum Refused {
    /// The route needs more action bytes than this build allows (`have` is the limit).
    TooLarge { need: usize, have: usize },
    /// The route asks a signer other than the account, or is otherwise not one this account can run.
    NotForThisAccount,
    Unreadable(String),
}

/// A quote, as the holder sees it, with what is needed to build the action.
#[derive(Clone, Debug)]
pub struct Quote { pub input: Pubkey, pub output: Pubkey, pub amount_in: u64, pub out_expected: u64, pub out_min: u64, pub route: String, raw: Value }

impl Quote {
    /// The integrator's fee the quote already takes out of `out_expected`, in the output token's base units (zero
    /// when the quote asked for none).
    pub fn platform_fee(&self) -> u64 {
        self.raw.get("platformFee").and_then(|f| f.get("amount")).and_then(Value::as_str).and_then(|s| s.parse().ok()).unwrap_or(0)
    }
}

pub fn quote(fetch: Fetch, input: &Pubkey, output: &Pubkey, amount_in: u64, slippage_bps: u16) -> Result<Quote, Refused> {
    let url = format!("{API}/quote?inputMint={}&outputMint={}&amount={amount_in}&slippageBps={slippage_bps}&maxAccounts=10&restrictIntermediateTokens=true",
                      crate::sol::b58(input), crate::sol::b58(output));
    let raw: Value = serde_json::from_slice(&fetch(&url, None).map_err(Refused::Unreadable)?).map_err(|_| Refused::Unreadable("quote does not parse".into()))?;
    parse_quote(raw)
}

pub fn parse_quote(raw: Value) -> Result<Quote, Refused> {
    let bad = || Refused::Unreadable("quote is missing a field".into());
    let num = |k: &str| raw.get(k).and_then(Value::as_str).and_then(|s| s.parse::<u64>().ok());
    let key = |k: &str| raw.get(k).and_then(Value::as_str).and_then(|s| pubkey(s).ok());
    let route = raw.get("routePlan").and_then(Value::as_array).map(|r| r.iter()
        .filter_map(|p| p.get("swapInfo")?.get("label")?.as_str().map(str::to_string)).collect::<Vec<_>>().join(" then ")).unwrap_or_default();
    Ok(Quote { input: key("inputMint").ok_or_else(bad)?, output: key("outputMint").ok_or_else(bad)?, amount_in: num("inAmount").ok_or_else(bad)?,
               out_expected: num("outAmount").ok_or_else(bad)?, out_min: num("otherAmountThreshold").ok_or_else(bad)?, route, raw })
}

/// Jupiter's swap instruction for `q`, with the account as the user.
pub fn route(fetch: Fetch, q: &Quote, vault: &Pubkey) -> Result<Value, Refused> {
    let body = json!({ "quoteResponse": q.raw, "userPublicKey": crate::sol::b58(vault), "wrapAndUnwrapSol": false, "useSharedAccounts": true });
    let bytes = serde_json::to_vec(&body).map_err(|_| Refused::Unreadable("request does not encode".into()))?;
    serde_json::from_slice(&fetch(&format!("{API}/swap-instructions"), Some(&bytes)).map_err(Refused::Unreadable)?)
        .map_err(|_| Refused::Unreadable("route does not parse".into()))
}

fn invoke_from(ix: &Value, vault: &Pubkey) -> Result<fr::Kind, Refused> {
    let bad = || Refused::Unreadable("instruction is missing a field".into());
    let program = ix.get("programId").and_then(Value::as_str).and_then(|s| pubkey(s).ok()).ok_or_else(bad)?;
    let data = ix.get("data").and_then(Value::as_str).and_then(b64).ok_or_else(bad)?;
    let mut metas = Vec::new();
    for a in ix.get("accounts").and_then(Value::as_array).ok_or_else(bad)? {
        let pk = a.get("pubkey").and_then(Value::as_str).and_then(|s| pubkey(s).ok()).ok_or_else(bad)?;
        let is_signer = a.get("isSigner").and_then(Value::as_bool).unwrap_or(false);
        // the account's PDA is the only signer FR-CCR can provide
        if is_signer && pk != *vault { return Err(Refused::NotForThisAccount); }
        metas.push(fr::Meta { pubkey: pk, is_signer, is_writable: a.get("isWritable").and_then(Value::as_bool).unwrap_or(false) });
    }
    Ok(fr::Kind::Invoke { program, metas, data })
}

/// The token accounts the swap uses that must exist before the reveal: the account's input and output token
/// accounts (wrapped SOL for SOL). The engine creates the missing ones with the fee payer.
pub fn needed_accounts(q: &Quote, vault: &Pubkey) -> Vec<(Pubkey, Pubkey)> {
    let token = pubkey(tokens::TOKEN).unwrap_or([0; 32]);
    [q.input, q.output].iter().filter_map(|m| tokens::ata(vault, m, &token).map(|a| (a, *m))).collect()
}

/// The action for `q` on the route Jupiter returned. Only the classic token program's mints are handled for now
/// (both stablecoins and wrapped SOL are), so a Token-2022 mint is refused.
/// A swap as FR-CCR actions. Selling SOL takes two: `wrap` moves the SOL into the account's own wrapped-SOL account,
/// then `swap` syncs it, swaps and unwraps. They cannot share one action: a call out syncs only the accounts it names,
/// so a direct lamport move followed by SyncNative (which names only the wrapped account) is refused as unbalanced,
/// and the Token program refuses SyncNative with the vault added.
#[derive(Debug)]
pub struct Plan { pub wrap: Option<fr::Kind>, pub swap: fr::Kind }

/// `path_len`: the longest Merkle path the account's reveal can carry (the engine passes its tree's).
pub fn action(q: &Quote, route: &Value, vault: &Pubkey, path_len: usize) -> Result<Plan, Refused> {
    let wsol = pubkey(WSOL).map_err(|_| Refused::NotForThisAccount)?;
    let token = pubkey(tokens::TOKEN).map_err(|_| Refused::NotForThisAccount)?;
    let swap = invoke_from(route.get("swapInstruction").ok_or(Refused::NotForThisAccount)?, vault)?;
    let ata = |m: &Pubkey| tokens::ata(vault, m, &token).ok_or(Refused::NotForThisAccount);
    let (sol_in, sol_out) = (q.input == wsol, q.output == wsol);
    let m = |pubkey: Pubkey, is_signer: bool, is_writable: bool| fr::Meta { pubkey, is_signer, is_writable };
    let close = |a: Pubkey| fr::Kind::Invoke { program: token, data: vec![9], metas: vec![m(a, false, true), m(*vault, false, true), m(*vault, true, false)] };
    let i64_of = |x: u64| i64::try_from(x).map_err(|_| Refused::NotForThisAccount);
    let mut items = Vec::new();
    let mut expect = Vec::new();
    let wrap = if sol_in {
        let w = ata(&wsol)?;
        items.push(fr::Kind::Invoke { program: token, data: vec![17], metas: vec![m(w, false, true)] });
        // the SOL already left in the wrap; here the account's SOL can only come back (the wrapped account's rent and
        // anything unspent, when it closes)
        expect.push(fr::Expect { account: *vault, what: fr::EXPECT_LAMPORTS, min: 0, max: i64::MAX });
        Some(fr::Kind::Transfer { to: w, lamports: q.amount_in })
    } else {
        let a = ata(&q.input)?;
        expect.push(fr::Expect { account: a, what: fr::EXPECT_TOKEN, min: -i64_of(q.amount_in)?, max: -i64_of(q.amount_in)? });
        None
    };
    items.push(swap);
    if sol_in || sol_out { items.push(close(ata(&wsol)?)); }
    if sol_out {
        expect.push(fr::Expect { account: *vault, what: fr::EXPECT_LAMPORTS, min: i64_of(q.out_min)?, max: i64::MAX });
    } else {
        expect.push(fr::Expect { account: ata(&q.output)?, what: fr::EXPECT_TOKEN, min: i64_of(q.out_min)?, max: i64::MAX });
    }
    let kind = fr::Kind::Bound { expect, inner: Box::new(fr::Kind::Batch(items)) };
    // the action, as committed, carries the cluster, program, label and attempt too: leave room for them
    let need = kind.encode().len() + 160;
    if need > fr::MAX_ACTION_BYTES { return Err(Refused::TooLarge { need, have: fr::MAX_ACTION_BYTES }); }
    let whole = reveal_size(&kind, vault, path_len);
    if whole > fr::TX_LIMIT { return Err(Refused::TooLarge { need: whole, have: fr::TX_LIMIT }); }
    Ok(Plan { wrap, swap: kind })
}

/// The bytes a reveal of `kind` takes on the wire, counted generously: an ed25519 fee payer, two compute-budget
/// instructions, three vote witnesses, a path of `path_len` digests and every account written out in full (no lookup
/// table), with the committed action's 160-byte envelope on top.
pub fn reveal_size(kind: &fr::Kind, vault: &Pubkey, path_len: usize) -> usize {
    let act = kind.encode().len() + 160;
    let mut keys: Vec<Pubkey> = vec![[0xfe; 32], [0xfd; 32], [0xfc; 32], *vault, [0xfb; 32], [0xfa; 32], [0xf9; 32]];
    for m in crate::ix::remaining(kind, vault) { if !keys.contains(&m.key) { keys.push(m.key); } }
    let metas = 1 + 3 + crate::ix::remaining(kind, vault).len();
    let data = 8 + 1 + 8 + 4 + 2 * fr::N + 4 + path_len * fr::N + 4 + act + 1;
    let budget = 2 * (1 + 1 + 1 + 9);
    1 + 64 + 3 + 1 + keys.len() * 32 + 32 + 1 + budget + 1 + 1 + metas + 2 + data
}

fn b64(s: &str) -> Option<Vec<u8>> {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::with_capacity(s.len() * 3 / 4);
    let (mut acc, mut bits) = (0u32, 0u32);
    for c in s.bytes().filter(|&c| c != b'=') {
        let v = u32::try_from(T.iter().position(|&t| t == c)?).ok()?;
        acc = (acc << 6) | v;
        bits += 6;
        if bits >= 8 { bits -= 8; out.push(u8::try_from((acc >> bits) & 0xff).ok()?); }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> (Value, Pubkey) {
        let f: Value = serde_json::from_str(include_str!("../tests/fixtures/jupiter-sol-usdc.json")).unwrap();
        let vault = pubkey(f["vault"].as_str().unwrap()).unwrap();
        (f, vault)
    }

    #[test]
    fn a_live_route_becomes_a_bound_batch_signed_only_by_the_account() {
        let (f, vault) = fixture();
        let q = parse_quote(f["quote"].clone()).unwrap();
        assert!(q.out_min <= q.out_expected && q.out_min > 0);
        match action(&q, &f["instructions"], &vault, 16) {
            Ok(Plan { wrap: Some(fr::Kind::Transfer { lamports, .. }), swap: fr::Kind::Bound { expect, inner } }) => {
                assert_eq!(lamports, q.amount_in, "the wrap moves exactly the amount in");
                assert_eq!(expect.len(), 2);
                assert_eq!(expect[0].min, 0, "the swap itself takes no SOL from the account");
                assert!(expect[1].min >= i64::try_from(q.out_min).unwrap(), "the output is bound to at least the quote less slippage");
                let fr::Kind::Batch(items) = *inner else { panic!("batch") };
                assert_eq!(items.len(), 3, "sync, swap, unwrap");
                let k = fr::Kind::Bound { expect, inner: Box::new(fr::Kind::Batch(items)) };
                let whole = reveal_size(&k, &vault, 16);
                assert!(whole <= 4096, "the whole reveal ({whole} bytes) fits today's 4 KB transactions");
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_route_asking_another_signer_is_refused() {
        let (mut f, vault) = fixture();
        if let Some(a) = f["instructions"]["swapInstruction"]["accounts"].as_array_mut() {
            a.push(json!({ "pubkey": "11111111111111111111111111111112", "isSigner": true, "isWritable": false }));
        }
        let q = parse_quote(f["quote"].clone()).unwrap();
        assert!(matches!(action(&q, &f["instructions"], &vault, 16), Err(Refused::NotForThisAccount)));
    }

    /// Prints the bytes a whole reveal of the live route takes on the wire (mainnet tree height 16, three vote
    /// witnesses, an ed25519 fee payer, two compute-budget instructions), with every account inline and with the
    /// route's accounts in a lookup table. Run with --nocapture under tx8k.
    #[test]
    fn the_whole_reveal_size() {
        let (f, vault) = fixture();
        let q = parse_quote(f["quote"].clone()).unwrap();
        let Ok(Plan { swap: kind, .. }) = action(&q, &f["instructions"], &vault, 16) else { return };
        let act = kind.encode();
        let path = vec![[0u8; fr::N]; 16];
        let votes = [[9u8; 32], [10u8; 32], [11u8; 32]];
        let rem = crate::ix::remaining(&kind, &vault);
        let program = [1u8; 32];
        let ix = crate::ix::reveal(&program, &vault, 0, 0, 0, &[0; fr::N], &[0; fr::N], &path, &act, &rem, &votes).unwrap();
        let mut keys: Vec<Pubkey> = vec![[2u8; 32], program, [3u8; 32]];
        for m in &ix.accounts { if !keys.contains(&m.key) { keys.push(m.key); } }
        let budget = 2 * (1 + 1 + 1 + 9); // two compute-budget instructions, no accounts
        let body = |inline: usize| 1 + 64 + 3 + 1 + inline * 32 + 32 + 1 + budget + 1 + 1 + ix.accounts.len() + 2 + ix.data.len();
        let all = body(keys.len());
        // with a lookup table: payer, program, compute budget and the vault inline, the rest by one-byte index
        let alt = body(4) + 32 + 2 + (keys.len() - 4) + 1;
        println!("action {} B, reveal data {} B, {} accounts ({} unique); whole transaction {} B inline, {} B with a lookup table",
                 act.len(), ix.data.len(), ix.accounts.len(), keys.len(), all, alt);
    }

    #[test]
    fn a_route_whose_reveal_would_not_fit_is_refused_before_any_commit() {
        let (mut f, vault) = fixture();
        if let Some(a) = f["instructions"]["swapInstruction"]["accounts"].as_array_mut() {
            for k in 0..u8::try_from(fr::TX_LIMIT / 100).unwrap() {
                a.push(json!({ "pubkey": bs58::encode([k.wrapping_add(100); 32]).into_string(), "isSigner": false, "isWritable": false }));
            }
        }
        let q = parse_quote(f["quote"].clone()).unwrap();
        assert!(matches!(action(&q, &f["instructions"], &vault, 16), Err(Refused::TooLarge { .. })));
    }

    #[test]
    fn base64_reads() { assert_eq!(b64("aGVsbG8="), Some(b"hello".to_vec())); assert_eq!(b64("AQID"), Some(vec![1, 2, 3])); }
}

/// A `Fetch` that goes straight to the network. Jupiter then sees this machine's address and the amounts asked
/// for, so a host on a private route must not use it.
pub fn direct(url: &str, body: Option<&[u8]>) -> Result<Vec<u8>, String> {
    let agent = ureq::AgentBuilder::new().timeout(std::time::Duration::from_secs(20)).build();
    let r = match body {
        None => agent.get(url).call(),
        Some(b) => agent.post(url).set("Content-Type", "application/json").send_bytes(b),
    }.map_err(|e| match e { ureq::Error::Status(c, _) => format!("market: HTTP {c}"), ureq::Error::Transport(t) => format!("market: {}", t.kind()) })?;
    let mut out = Vec::new();
    std::io::Read::read_to_end(&mut std::io::Read::take(r.into_reader(), 4 << 20), &mut out).map_err(|_| "market: reply unreadable".to_string())?;
    Ok(out)
}
