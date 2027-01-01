//! JSON-RPC to Solana providers (Solana documentation, "RPC HTTP methods").
//!
//! Replies are untrusted: each is parsed into a fixed type, and a reply that does not fit is an error, never a
//! default. Provider URLs carry API keys, so no error from this module contains a URL; a failure is reported as the
//! provider's name with an HTTP status, a transport error kind or the provider's own message.

use base64::{engine::general_purpose::STANDARD as B64, Engine as _};
use serde::de::DeserializeOwned;
use serde::Deserialize;
use serde_json::{json, Value};
use std::time::Duration;

pub struct Rpc {
    /// A name that is safe to print, such as "helius". The URL is never printed.
    pub name: String,
    url: String,
    agent: ureq::Agent,
    /// When set, every call goes through this instead of a direct connection (for example a privacy relay).
    via: Option<std::sync::Arc<dyn Transport>>,
}

/// Carries one JSON-RPC body to a provider and brings back its answer, by whatever route the wallet chooses.
/// Errors must not carry URLs or keys.
pub trait Transport: Send + Sync {
    fn post(&self, body: &[u8]) -> Result<Vec<u8>, String>;
}

/// The largest answer read through a transport, the same cap ureq applies to a direct one.
const MAX_REPLY: usize = 10 * 1024 * 1024;

pub struct Account { pub data: Vec<u8>, pub lamports: u64, pub slot: u64, pub owner: String }

/// One entry of an address's history (getSignaturesForAddress), newest first.
#[derive(Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct SigInfo { pub signature: String, pub slot: u64, pub block_time: Option<i64>, pub err: Option<Value> }

/// A confirmed transaction, as much of it as the ledger needs: account keys, instructions with base58 data, and the
/// balances before and after.
#[derive(Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct TxInstruction { pub program_id_index: u8, pub accounts: Vec<u8>, pub data: String }
#[derive(Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct TxMessage { pub account_keys: Vec<String>, pub instructions: Vec<TxInstruction> }
#[derive(Deserialize, Clone, Debug)]
pub struct TxBody { pub message: TxMessage }
#[derive(Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct TxMeta { pub err: Option<Value>, pub fee: u64, pub pre_balances: Vec<u64>, pub post_balances: Vec<u64> }
#[derive(Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct Tx { pub slot: u64, pub block_time: Option<i64>, pub transaction: TxBody, pub meta: TxMeta }

#[derive(Deserialize)]
struct Reply<T> { result: Option<T>, error: Option<RpcError> }
#[derive(Deserialize)]
struct RpcError { message: String }
#[derive(Deserialize)]
struct Context { slot: u64 }
#[derive(Deserialize)]
struct WithContext<T> { context: Context, value: T }
#[derive(Deserialize)]
struct AccountValue { data: (String, String), lamports: u64, owner: String }
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Blockhash { blockhash: String }
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct SigStatus { err: Option<Value>, confirmation_status: Option<String> }
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct VoteAccount { vote_pubkey: String, activated_stake: u64 }
#[derive(Deserialize)]
struct VoteAccounts { current: Vec<VoteAccount> }

/// Account data above 64 KiB is refused before decoding (base64 holds 3 bytes in 4 characters): an FR-CCR vault is
/// 1,192 bytes, and a provider must not make the wallet decode an arbitrarily large blob.
const MAX_ACCOUNT_BASE64: usize = 4 * 64 * 1024 / 3 + 4;

impl Rpc {
    pub fn new(name: &str, url: &str) -> Self {
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(15)).build();
        Rpc { name: name.into(), url: url.into(), agent, via: None }
    }

    /// A provider reached through a transport, never directly.
    pub fn via(name: &str, transport: std::sync::Arc<dyn Transport>) -> Self {
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(15)).build();
        Rpc { name: name.into(), url: String::new(), agent, via: Some(transport) }
    }

    fn call<T: DeserializeOwned>(&self, method: &str, params: Value) -> Result<T, String> {
        let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
        let reply: Reply<T> = if let Some(via) = &self.via {
            let bytes = serde_json::to_vec(&body).map_err(|_| format!("{}: {method}: request does not encode", self.name))?;
            let answer = via.post(&bytes).map_err(|e| format!("{}: {method}: {e}", self.name))?;
            if answer.len() > MAX_REPLY { return Err(format!("{}: {method}: reply too large", self.name)); }
            serde_json::from_slice(&answer).map_err(|_| format!("{}: {method}: reply does not parse", self.name))?
        } else {
            let r = self.agent.post(&self.url).send_json(body).map_err(|e| match e {
                ureq::Error::Status(code, _) => format!("{}: {method}: HTTP {code}", self.name),
                ureq::Error::Transport(t) => format!("{}: {method}: {}", self.name, t.kind()),
            })?;
            // ureq caps a reply read into memory at 10 MB
            r.into_json().map_err(|_| format!("{}: {method}: reply does not parse", self.name))?
        };
        match (reply.result, reply.error) {
            (_, Some(e)) => Err(format!("{}: {method}: {}", self.name, e.message.chars().take(200).collect::<String>())),
            (Some(v), None) => Ok(v),
            (None, None) => Err(format!("{}: {method}: empty reply", self.name)),
        }
    }

    /// The token accounts `owner` holds under `program`, as the provider's jsonParsed reply (tokens::parse_holdings).
    pub fn token_accounts(&self, owner: &str, program: &str) -> Result<Value, String> {
        self.call("getTokenAccountsByOwner", json!([owner, { "programId": program }, { "encoding": "jsonParsed", "commitment": "confirmed" }]))
    }

    /// The account at `commitment`, with the slot the provider answered at, or None if the account does not exist.
    pub fn account(&self, addr: &str, commitment: &str) -> Result<Option<Account>, String> {
        let r: WithContext<Option<AccountValue>> =
            self.call("getAccountInfo", json!([addr, { "commitment": commitment, "encoding": "base64" }]))?;
        let Some(v) = r.value else { return Ok(None) };
        if v.data.1 != "base64" || v.data.0.len() > MAX_ACCOUNT_BASE64 {
            return Err(format!("{}: getAccountInfo: unexpected data", self.name));
        }
        let data = B64.decode(&v.data.0).map_err(|_| format!("{}: getAccountInfo: data is not base64", self.name))?;
        Ok(Some(Account { data, lamports: v.lamports, slot: r.context.slot, owner: v.owner }))
    }

    /// Two accounts read in one call, so both come from the same bank (quantum-strict reads the vault and Afterglow's
    /// checkpoint together), with the slot the provider answered at.
    pub fn accounts2(&self, a: &str, b: &str, commitment: &str) -> Result<(Option<Account>, Option<Account>, u64), String> {
        let r: WithContext<Vec<Option<AccountValue>>> =
            self.call("getMultipleAccounts", json!([[a, b], { "commitment": commitment, "encoding": "base64" }]))?;
        if r.value.len() != 2 { return Err(format!("{}: getMultipleAccounts: wrong count", self.name)); }
        let slot = r.context.slot;
        let mut out = r.value.into_iter().map(|v| -> Result<Option<Account>, String> {
            let Some(v) = v else { return Ok(None) };
            if v.data.1 != "base64" || v.data.0.len() > MAX_ACCOUNT_BASE64 {
                return Err(format!("{}: getMultipleAccounts: unexpected data", self.name));
            }
            let data = B64.decode(&v.data.0).map_err(|_| format!("{}: getMultipleAccounts: data is not base64", self.name))?;
            Ok(Some(Account { data, lamports: v.lamports, slot, owner: v.owner }))
        });
        let (x, y) = (out.next().unwrap_or(Ok(None))?, out.next().unwrap_or(Ok(None))?);
        Ok((x, y, slot))
    }

    /// The current epoch.
    pub fn epoch(&self) -> Result<u64, String> {
        #[derive(Deserialize)]
        struct EpochInfo { epoch: u64 }
        Ok(self.call::<EpochInfo>("getEpochInfo", json!([{ "commitment": "confirmed" }]))?.epoch)
    }

    /// The cluster's genesis hash (base58).
    pub fn genesis(&self) -> Result<String, String> { self.call("getGenesisHash", json!([])) }

    pub fn slot(&self, commitment: &str) -> Result<u64, String> {
        self.call("getSlot", json!([{ "commitment": commitment }]))
    }

    pub fn blockhash(&self) -> Result<[u8; 32], String> {
        let r: WithContext<Blockhash> = self.call("getLatestBlockhash", json!([{ "commitment": "confirmed" }]))?;
        crate::sol::pubkey(&r.value.blockhash).map_err(|e| format!("{}: getLatestBlockhash: {e}", self.name))
    }

    pub fn balance(&self, addr: &str) -> Result<u64, String> {
        let r: WithContext<u64> = self.call("getBalance", json!([addr, { "commitment": "confirmed" }]))?;
        Ok(r.value)
    }

    /// Send signed bytes as they are. Preflight is skipped: the program decides, and a provider's failed simulation
    /// must not stop a send that the cluster would accept.
    pub fn send(&self, tx: &[u8]) -> Result<(), String> {
        let _sig: String = self.call("sendTransaction",
            json!([B64.encode(tx), { "encoding": "base64", "skipPreflight": true, "preflightCommitment": "confirmed" }]))?;
        Ok(())
    }

    /// Run signed bytes without landing them (signatures not checked, blockhash replaced): Ok(Ok(units)) when the
    /// transaction would succeed, Ok(Err(error)) when it would fail. For tests and checks against a local validator.
    pub fn simulate(&self, tx: &[u8]) -> Result<Result<u64, String>, String> {
        #[derive(Deserialize)]
        struct Sim { err: Option<Value>, #[serde(rename = "unitsConsumed")] units: Option<u64> }
        let r: WithContext<Sim> = self.call("simulateTransaction", json!([B64.encode(tx),
            { "encoding": "base64", "sigVerify": false, "replaceRecentBlockhash": true, "commitment": "processed" }]))?;
        Ok(match r.value.err { Some(e) => Err(e.to_string()), None => Ok(r.value.units.unwrap_or(0)) })
    }

    /// Some(Ok) once confirmed, Some(Err) if it failed on chain, None while the provider does not know it yet.
    pub fn status(&self, sig: &str) -> Result<Option<Result<(), String>>, String> {
        let r: WithContext<Vec<Option<SigStatus>>> = self.call("getSignatureStatuses", json!([[sig]]))?;
        let Some(Some(s)) = r.value.into_iter().next() else { return Ok(None) };
        if let Some(e) = s.err { return Ok(Some(Err(e.to_string().chars().take(300).collect()))); }
        Ok(match s.confirmation_status.as_deref() {
            Some("confirmed") | Some("finalized") => Some(Ok(())),
            _ => None,
        })
    }

    /// Vote accounts of the `n` validators with the most active stake: the reveal's finality witness.
    /// Up to `limit` (at most 1,000) of the address's transactions, newest first, stopping at `until` if given.
    pub fn signatures(&self, addr: &str, limit: usize, until: Option<&str>) -> Result<Vec<SigInfo>, String> {
        let o = match until {
            Some(u) => json!({ "limit": limit.min(1000), "commitment": "confirmed", "until": u }),
            None => json!({ "limit": limit.min(1000), "commitment": "confirmed" }),
        };
        self.call("getSignaturesForAddress", json!([addr, o]))
    }

    /// A confirmed transaction, legacy or version 0/1, or None if the provider does not have it.
    pub fn transaction(&self, sig: &str) -> Result<Option<Tx>, String> {
        match self.call::<Option<Tx>>("getTransaction", json!([sig, { "encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1 }])) {
            // a null result is "not found", which the generic reader reports as an empty reply
            Err(e) if e.ends_with("empty reply") => Ok(None),
            r => r,
        }
    }

    pub fn top_votes(&self, n: usize) -> Result<Vec<String>, String> {
        let mut v: VoteAccounts = self.call("getVoteAccounts", json!([]))?;
        v.current.sort_by(|a, b| b.activated_stake.cmp(&a.activated_stake));
        Ok(v.current.into_iter().take(n).map(|x| x.vote_pubkey).collect())
    }

    pub fn airdrop(&self, addr: &str, lamports: u64) -> Result<(), String> {
        let _sig: String = self.call("requestAirdrop", json!([addr, lamports]))?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A provider URL with an API key in it must not appear in any error, whatever fails.
    #[test]
    fn errors_never_contain_the_url() {
        let secret = "k3y-0000-1111-2222";
        for url in [format!("http://127.0.0.1:1/?api-key={secret}"), format!("http://{secret}.invalid/")] {
            let r = Rpc::new("test", &url);
            let e = r.slot("finalized").expect_err("nothing listens there");
            assert!(!e.contains(secret) && !e.contains("127.0.0.1"), "error leaks the URL: {e}");
        }
    }
}
