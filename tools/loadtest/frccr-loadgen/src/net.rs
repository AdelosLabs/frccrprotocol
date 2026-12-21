//! JSON-RPC reads the generator needs (the engine's client covers one account at a time; a load test reads in bulk),
//! and the sinks that carry signed transactions to the leader.

use base64::{engine::general_purpose::STANDARD as B64, Engine as _};
use serde_json::{json, Value};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;

#[derive(Clone)]
pub struct Rpc { url: String, agent: ureq::Agent }

impl Rpc {
    pub fn new(url: &str) -> Self {
        Rpc { url: url.into(), agent: ureq::AgentBuilder::new().timeout(Duration::from_secs(30)).build() }
    }

    pub fn call(&self, method: &str, params: Value) -> Result<Value, String> {
        let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
        let r: Value = self.agent.post(&self.url).send_json(body).map_err(|e| format!("{method}: {e}"))?
            .into_json().map_err(|e| format!("{method}: {e}"))?;
        if let Some(e) = r.get("error") { return Err(format!("{method}: {e}")); }
        r.get("result").cloned().ok_or_else(|| format!("{method}: no result"))
    }

    pub fn slot(&self, commitment: &str) -> Result<u64, String> {
        self.call("getSlot", json!([{ "commitment": commitment }]))?.as_u64().ok_or_else(|| "getSlot: not a number".into())
    }

    pub fn blockhash(&self) -> Result<[u8; 32], String> {
        let v = self.call("getLatestBlockhash", json!([{ "commitment": "confirmed" }]))?;
        let s = v.pointer("/value/blockhash").and_then(Value::as_str).ok_or("getLatestBlockhash: no blockhash")?;
        frccr_engine::sol::pubkey(s)
    }

    pub fn send(&self, wire: &[u8]) -> Result<(), String> {
        self.call("sendTransaction", json!([B64.encode(wire), { "encoding": "base64", "skipPreflight": true, "maxRetries": 0 }]))
            .map(|_| ())
    }

    pub fn blocks(&self, from: u64, to: u64) -> Result<Vec<u64>, String> {
        let v = self.call("getBlocks", json!([from, to, { "commitment": "confirmed" }]))?;
        Ok(v.as_array().ok_or("getBlocks: not an array")?.iter().filter_map(Value::as_u64).collect())
    }

    pub fn block(&self, slot: u64) -> Result<Value, String> {
        self.call("getBlock", json!([slot, { "encoding": "json", "transactionDetails": "full", "rewards": false,
                                             "maxSupportedTransactionVersion": 1, "commitment": "confirmed" }]))
    }
}

/// Where signed transactions go. `submit` must not block the caller for long; failures are counted, not returned,
/// because a load generator that stops on one refused send measures nothing.
pub trait Sink: Send + Sync {
    fn submit(&self, wire: Vec<u8>);
    fn sent(&self) -> u64;
    fn failed(&self) -> u64;
}

/// Sends through the RPC's sendTransaction from a pool of threads. For checking a run on a local validator; the
/// measured runs use the QUIC sink, straight to the leader's TPU, which is what the plan specifies.
pub struct RpcSink { tx: Mutex<Option<mpsc::SyncSender<Vec<u8>>>>, sent: Arc<AtomicU64>, failed: Arc<AtomicU64>,
                     workers: Mutex<Vec<std::thread::JoinHandle<()>>> }

impl RpcSink {
    pub fn new(rpc: &Rpc, threads: usize) -> Self {
        let (tx, rx) = mpsc::sync_channel::<Vec<u8>>(65_536);
        let rx = Arc::new(Mutex::new(rx));
        let (sent, failed) = (Arc::new(AtomicU64::new(0)), Arc::new(AtomicU64::new(0)));
        let workers = (0..threads.max(1)).map(|_| {
            let (rx, rpc, sent, failed) = (Arc::clone(&rx), rpc.clone(), Arc::clone(&sent), Arc::clone(&failed));
            std::thread::spawn(move || loop {
                let next = match rx.lock() { Ok(g) => g.recv(), Err(_) => return };
                let Ok(wire) = next else { return };
                match rpc.send(&wire) {
                    Ok(()) => { sent.fetch_add(1, Ordering::Relaxed); }
                    Err(_) => { failed.fetch_add(1, Ordering::Relaxed); }
                }
            })
        }).collect();
        RpcSink { tx: Mutex::new(Some(tx)), sent, failed, workers: Mutex::new(workers) }
    }

    /// Stop taking work and wait until everything queued has gone out.
    pub fn drain(&self) {
        if let Ok(mut g) = self.tx.lock() { g.take(); }
        if let Ok(mut w) = self.workers.lock() { for h in w.drain(..) { let _ = h.join(); } }
    }
}

impl Sink for RpcSink {
    fn submit(&self, wire: Vec<u8>) {
        let ok = self.tx.lock().ok().and_then(|g| g.as_ref().map(|t| t.send(wire).is_ok())).unwrap_or(false);
        if !ok { self.failed.fetch_add(1, Ordering::Relaxed); }
    }
    fn sent(&self) -> u64 { self.sent.load(Ordering::Relaxed) }
    fn failed(&self) -> u64 { self.failed.load(Ordering::Relaxed) }
}
