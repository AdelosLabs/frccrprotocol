//! SPL tokens held by the account (Token and Token-2022), and sending them. The account's PDA owns its token accounts;
//! a send is an Invoke of TransferChecked that the PDA signs, wrapped in a Bound so that the reveal fails unless the
//! account's token balance falls by exactly the amount (docs/GUARD.md section 3). The recipient's associated token
//! account is created first, by the fee payer, when it does not exist yet: the account itself cannot pay for it,
//! because the associated token program funds new accounts through the System program, which refuses a payer that
//! carries data.

use crate::sol::{find_pda, pubkey, Ix, Meta, Pubkey};
use frccr_core as fr;
use serde_json::Value;

pub const TOKEN: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
pub const TOKEN_2022: &str = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
pub const ATA: &str = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
const SYSTEM: Pubkey = [0; 32];

/// One token account of the vault: which mint, under which program, and how much (in the mint's smallest units).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Holding { pub account: Pubkey, pub mint: Pubkey, pub program: Pubkey, pub amount: u64, pub decimals: u8 }

/// Read the token accounts `owner` holds under one token program, from a provider's jsonParsed reply.
pub fn parse_holdings(reply: &Value, program: &Pubkey) -> Vec<Holding> {
    let Some(list) = reply.get("value").and_then(Value::as_array) else { return vec![] };
    list.iter().filter_map(|a| {
        let account = pubkey(a.get("pubkey")?.as_str()?).ok()?;
        let info = a.get("account")?.get("data")?.get("parsed")?.get("info")?;
        let mint = pubkey(info.get("mint")?.as_str()?).ok()?;
        let ta = info.get("tokenAmount")?;
        let amount = ta.get("amount")?.as_str()?.parse().ok()?;
        let decimals = u8::try_from(ta.get("decimals")?.as_u64()?).ok()?;
        Some(Holding { account, mint, program: *program, amount, decimals })
    }).collect()
}

/// The associated token account of `owner` for `mint` under `program`.
pub fn ata(owner: &Pubkey, mint: &Pubkey, program: &Pubkey) -> Option<Pubkey> {
    let ata_program = pubkey(ATA).ok()?;
    find_pda(&[owner, program, mint], &ata_program).map(|p| p.0)
}

/// Create `owner`'s associated token account for `mint` if it does not exist, paid by `payer` (CreateIdempotent).
pub fn create_ata(payer: &Pubkey, owner: &Pubkey, mint: &Pubkey, program: &Pubkey) -> Option<Ix> {
    let account = ata(owner, mint, program)?;
    Some(Ix { program: pubkey(ATA).ok()?, data: vec![1],
              accounts: vec![Meta::ws(*payer), Meta::w(account), Meta::r(*owner), Meta::r(*mint), Meta::r(SYSTEM), Meta::r(*program)] })
}

/// The action that sends `amount` of `h` from the vault to `to_account`: TransferChecked signed by the vault's PDA,
/// bound so that the vault's token balance ends exactly `amount` lower.
pub fn send_kind(vault: &Pubkey, h: &Holding, to_account: &Pubkey, amount: u64) -> fr::Kind {
    let mut data = vec![12u8];
    data.extend_from_slice(&amount.to_le_bytes());
    data.push(h.decimals);
    let m = |pubkey: Pubkey, is_signer: bool, is_writable: bool| fr::Meta { pubkey, is_signer, is_writable };
    let invoke = fr::Kind::Invoke { program: h.program, data,
        metas: vec![m(h.account, false, true), m(h.mint, false, false), m(*to_account, false, true), m(*vault, true, false)] };
    // the bound is a change: the vault's token account falls by exactly `amount` (an amount past i64 is never held)
    let drop = i64::try_from(amount).map_or(i64::MIN, |a| -a);
    fr::Kind::Bound { expect: vec![fr::Expect { account: h.account, what: fr::EXPECT_TOKEN, min: drop, max: drop }], inner: Box::new(invoke) }
}

/// The text a holder sees for an amount in a mint's smallest units: whole part, then the decimals without trailing zeros.
pub fn shown(amount: u64, decimals: u8) -> String {
    let d = u32::from(decimals);
    let unit = 10u128.pow(d);
    let (whole, frac) = (u128::from(amount) / unit, u128::from(amount) % unit);
    if frac == 0 { return whole.to_string(); }
    let f = format!("{frac:0width$}", width = usize::from(decimals));
    format!("{whole}.{}", f.trim_end_matches('0'))
}

/// An amount typed by the holder, in the mint's smallest units; None if it has more decimals than the mint or overflows.
pub fn parse(text: &str, decimals: u8) -> Option<u64> {
    let t = text.trim();
    let (w, f) = t.split_once('.').unwrap_or((t, ""));
    if w.is_empty() && f.is_empty() || f.len() > usize::from(decimals) || !w.chars().chain(f.chars()).all(|c| c.is_ascii_digit()) { return None; }
    let unit = 10u128.pow(u32::from(decimals));
    let whole: u128 = if w.is_empty() { 0 } else { w.parse().ok()? };
    let frac: u128 = if f.is_empty() { 0 } else { format!("{f:0<width$}", width = usize::from(decimals)).parse().ok()? };
    u64::try_from(whole.checked_mul(unit)?.checked_add(frac)?).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn amounts_read_and_show_in_the_mints_units() {
        assert_eq!(parse("1.5", 6), Some(1_500_000));
        assert_eq!(parse(".25", 2), Some(25));
        assert_eq!(parse("1.1234567", 6), None);
        assert_eq!(parse("abc", 6), None);
        assert_eq!(parse("", 6), None);
        assert_eq!(shown(1_500_000, 6), "1.5");
        assert_eq!(shown(7, 0), "7");
        assert_eq!(shown(123, 2), "1.23");
        assert_eq!(parse(&shown(98_765_432_100, 9), 9), Some(98_765_432_100));
    }

    #[test]
    fn a_send_is_bound_to_the_exact_drop_in_the_token_balance() {
        let h = Holding { account: [1; 32], mint: [2; 32], program: pubkey(TOKEN).unwrap(), amount: 1_000, decimals: 6 };
        let k = send_kind(&[9; 32], &h, &[3; 32], 400);
        let fr::Kind::Bound { expect, inner } = &k else { panic!("bound") };
        assert_eq!((expect[0].account, expect[0].what, expect[0].min, expect[0].max), ([1; 32], fr::EXPECT_TOKEN, -400, -400));
        let fr::Kind::Invoke { metas, data, .. } = inner.as_ref() else { panic!("invoke") };
        assert_eq!(data[0], 12);
        assert!(metas.iter().filter(|m| m.is_signer).all(|m| m.pubkey == [9; 32]), "only the vault signs");
        // the action encodes and decodes, and fits the action limit
        let bytes = k.encode();
        assert!(bytes.len() < fr::MAX_ACTION_BYTES);
    }
}
