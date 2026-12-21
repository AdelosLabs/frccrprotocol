//! Handover codes: what the owner gives a guardian, an heir or themselves (the duress code). A code names the account
//! and the role, and carries the seed of a hash chain whose tip the account stores (docs/GUARD.md, section 4). It is
//! one line of base58 with a check, so a mistyped or truncated code is refused before anything is sent.
//!
//! A code is a secret: whoever holds it can stop the owner's held actions (guardian, duress) or start the heir's claim.
//! It cannot move money anywhere the owner did not name, and the owner can replace it at any time.

use frccr_core::{guard, h, Digest};
use zeroize::{Zeroize, Zeroizing};

const VERSION: u8 = 1;
const TAG_CHECK: &[u8] = b"frccr.code.check\0";
const LEN: usize = 1 + 1 + 32 + 48 + 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role { Guardian(u8), Duress, Heir }

impl Role {
    fn byte(self) -> u8 { match self { Role::Guardian(k) => k, Role::Duress => 2, Role::Heir => 3 } }
    fn from_byte(b: u8) -> Option<Role> { match b { 0 | 1 => Some(Role::Guardian(b)), 2 => Some(Role::Duress), 3 => Some(Role::Heir), _ => None } }
}

pub struct Code { pub role: Role, pub vault: [u8; 32], pub seed: Zeroizing<Digest> }

impl Drop for Code { fn drop(&mut self) { self.vault.zeroize(); } }

#[derive(Debug, PartialEq, Eq)]
pub enum Refused { NotACode, Mistyped, UnknownVersion }

impl Code {
    /// A new code for `role` on `vault`, from 48 fresh random bytes the caller drew from the operating system.
    pub fn new(role: Role, vault: [u8; 32], seed: Digest) -> Code { Code { role, vault, seed: Zeroizing::new(seed) } }

    /// The value the account stores for this code (the chain's tip).
    pub fn tip(&self) -> Digest { guard::chain_tip(&self.seed) }

    pub fn encode(&self) -> Zeroizing<String> {
        let mut b = Zeroizing::new(Vec::with_capacity(LEN));
        b.push(VERSION);
        b.push(self.role.byte());
        b.extend_from_slice(&self.vault);
        b.extend_from_slice(self.seed.as_slice());
        let c = h(TAG_CHECK, &[&b]);
        b.extend_from_slice(&c[..4]);
        Zeroizing::new(bs58::encode(b.as_slice()).into_string())
    }

    /// Read a code as typed or pasted; spaces and line breaks are ignored.
    pub fn decode(text: &str) -> Result<Code, Refused> {
        let t = Zeroizing::new(text.chars().filter(|c| !c.is_whitespace()).collect::<String>());
        let b = Zeroizing::new(bs58::decode(t.as_str()).into_vec().map_err(|_| Refused::NotACode)?);
        if b.len() != LEN { return Err(Refused::NotACode); }
        let (body, check) = b.split_at(LEN - 4);
        if h(TAG_CHECK, &[body])[..4] != *check { return Err(Refused::Mistyped); }
        if body[0] != VERSION { return Err(Refused::UnknownVersion); }
        let role = Role::from_byte(body[1]).ok_or(Refused::NotACode)?;
        let vault: [u8; 32] = body[2..34].try_into().map_err(|_| Refused::NotACode)?;
        let mut seed = Zeroizing::new([0u8; 48]);
        seed.copy_from_slice(&body[34..82]);
        Ok(Code { role, vault, seed })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_code_reads_back_and_a_typo_is_caught() {
        for role in [Role::Guardian(0), Role::Guardian(1), Role::Duress, Role::Heir] {
            let c = Code::new(role, [7; 32], [9; 48]);
            let text = c.encode();
            let back = Code::decode(&format!(" {} \n {}", &text[..20], &text[20..])).unwrap();
            assert_eq!((back.role, back.vault, *back.seed), (role, [7; 32], [9; 48]));
            assert_eq!(back.tip(), c.tip());
            // one character changed: refused as mistyped or not a code, never read as another code
            let mut bad: Vec<char> = text.chars().collect();
            bad[30] = if bad[30] == '2' { '3' } else { '2' };
            assert!(Code::decode(&bad.into_iter().collect::<String>()).is_err());
            assert!(Code::decode(&text[..text.len() - 1]).is_err());
        }
        assert_eq!(Code::decode("hello").err(), Some(Refused::NotACode));
    }
}
