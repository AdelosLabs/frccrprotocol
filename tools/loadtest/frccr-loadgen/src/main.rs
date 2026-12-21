//! frccr-loadgen: the generator for the FR-CCR block-capacity test (tools/loadtest/PLAN.md).
//!
//!   frccr-loadgen seed      --out seed.bin
//!   frccr-loadgen genesis   --seed seed.bin --count N [--relayers R] [--lamports L] --out primordial.yaml
//!   frccr-loadgen prepare   --seed seed.bin --count N --program <address> [--payments K] [--batch B] [--a-log2 16]
//!                           [--banded] [--dcom 8] [--cluster frccr-loadtest] [--threads T] --out prep.bin
//!   frccr-loadgen run       --seed seed.bin --prep prep.bin --rpc <url> --mode register|commits|reveals|payments|
//!                           pipelined|packed --rate R --seconds S --cu-commit U --cu-reveal U [--loaded BYTES]
//!                           [--pack P] [--relayers R] [--senders T] --out <dir>
//!
//! Keys are derived from the seed (keys.rs) and fund a private test cluster only.

mod keys;
mod net;
mod prep;
mod quic;
mod run;

use sha2::{Digest as _, Sha256};
use std::collections::HashMap;

fn args() -> Result<(String, HashMap<String, String>), String> {
    let mut it = std::env::args().skip(1);
    let cmd = it.next().ok_or("no command (seed, genesis, prepare, run)")?;
    let mut m = HashMap::new();
    while let Some(k) = it.next() {
        let k = k.strip_prefix("--").ok_or_else(|| format!("expected --flag, got {k}"))?.to_string();
        if k == "banded" { m.insert(k, "1".into()); continue; }
        let v = it.next().ok_or_else(|| format!("--{k} needs a value"))?;
        m.insert(k, v);
    }
    Ok((cmd, m))
}

fn get<'a>(m: &'a HashMap<String, String>, k: &str) -> Result<&'a str, String> {
    m.get(k).map(String::as_str).ok_or_else(|| format!("--{k} is required"))
}

fn num<T: std::str::FromStr>(m: &HashMap<String, String>, k: &str, default: Option<T>) -> Result<T, String> {
    match m.get(k) {
        Some(v) => v.parse().map_err(|_| format!("--{k}: not a number: {v}")),
        None => default.ok_or_else(|| format!("--{k} is required")),
    }
}

fn main() {
    if let Err(e) = real() { eprintln!("error: {e}"); std::process::exit(1); }
}

fn real() -> Result<(), String> {
    let (cmd, a) = args()?;
    match cmd.as_str() {
        "seed" => keys::create(get(&a, "out")?),
        "genesis" => {
            // the format solana-genesis reads with --primordial-accounts-file
            let m = keys::load(get(&a, "seed")?)?;
            let count: u32 = num(&a, "count", None)?;
            let relayers: u32 = num(&a, "relayers", Some(64))?;
            let lamports: u64 = num(&a, "lamports", Some(10_000_000_000))?;
            let mut y = String::with_capacity(usize::try_from(count).unwrap_or(0).saturating_mul(120));
            let mut put = |pk: [u8; 32], l: u64| {
                y.push_str(&format!("{}:\n  balance: {l}\n  owner: 11111111111111111111111111111111\n  data: \"\"\n  executable: false\n",
                                    bs58::encode(pk).into_string()));
            };
            for i in 0..count { put(keys::payer(&m, i).verifying_key().to_bytes(), lamports); }
            for r in 0..relayers { put(keys::relayer(&m, r).verifying_key().to_bytes(), lamports.saturating_mul(100)); }
            std::fs::write(get(&a, "out")?, y).map_err(|e| e.to_string())
        }
        "fund" => {
            // for a validator started without the genesis file (a local check): transfers from a funded key
            let m = keys::load(get(&a, "seed")?)?;
            let from = frccr_engine::sol::keypair_file(get(&a, "from")?)?;
            let rpc = net::Rpc::new(get(&a, "rpc")?);
            let count: u32 = num(&a, "count", None)?;
            let relayers: u32 = num(&a, "relayers", Some(4))?;
            let lamports: u64 = num(&a, "lamports", Some(2_000_000_000))?;
            let fk = from.verifying_key().to_bytes();
            let mut to: Vec<[u8; 32]> = (0..count).map(|i| keys::payer(&m, i).verifying_key().to_bytes()).collect();
            to.extend((0..relayers).map(|r| keys::relayer(&m, r).verifying_key().to_bytes()));
            for chunk in to.chunks(20) {
                let ixs: Vec<_> = chunk.iter().map(|t| frccr_engine::ix::transfer(&fk, t, lamports)).collect();
                let (wire, _) = frccr_engine::sol::transaction(&[&from], &ixs, &rpc.blockhash()?)?;
                rpc.send(&wire)?;
            }
            eprintln!("funded {} accounts", to.len());
            Ok(())
        }
        "prepare" => {
            let m = keys::load(get(&a, "seed")?)?;
            let height: u8 = num(&a, "a-log2", Some(16))?;
            let shape = if a.contains_key("banded") { frccr_core::SHAPE_BANDED } else { 0 };
            let cluster: [u8; 32] = Sha256::digest(a.get("cluster").map_or("frccr-loadtest", String::as_str).as_bytes()).into();
            let params = frccr_core::Params { cluster, a_log2: shape | height, m: 8, dcom: num(&a, "dcom", Some(8))?, drev: 150,
                                              d0: 1_000_000, g: 256, cap: 10 };
            if !params.validate() { return Err("these parameters do not validate".into()); }
            let c = prep::Config {
                count: num(&a, "count", None)?, payments: num(&a, "payments", Some(2))?, batch: num(&a, "batch", Some(1))?,
                params, program: frccr_engine::sol::pubkey(get(&a, "program")?)?,
                threads: num(&a, "threads", Some(std::thread::available_parallelism().map_or(4, |n| n.get())))?,
                falcon: num(&a, "falcon", Some(0))?,
            };
            if c.falcon > 0 && (c.payments != 1 || c.batch != 1) { return Err("--falcon needs --payments 1 --batch 1 (the payment is the grant)".into()); }
            if c.batch == 0 || c.payments == 0 { return Err("--batch and --payments must be at least 1".into()); }
            let t = std::time::Instant::now();
            let p = prep::build(&m, &c)?;
            eprintln!("prepared {} accounts in {:.1} s", p.accts.len(), t.elapsed().as_secs_f64());
            prep::save(&p, get(&a, "out")?)
        }
        "run" => {
            let m = keys::load(get(&a, "seed")?)?;
            let p = prep::load(get(&a, "prep")?)?;
            let mode = match get(&a, "mode")? {
                "register" => run::Mode::Register, "commits" => run::Mode::Commits, "reveals" => run::Mode::Reveals,
                "payments" => run::Mode::Payments, "pipelined" => run::Mode::Pipelined, "packed" => run::Mode::Packed, "quickpay" => run::Mode::QuickPay,
                x => return Err(format!("unknown mode {x}")),
            };
            let o = run::Opts { mode, rate: num(&a, "rate", None)?, seconds: num(&a, "seconds", Some(60))?,
                cu_commit: num(&a, "cu-commit", None)?, cu_reveal: num(&a, "cu-reveal", None)?, cu_quick: num(&a, "cu-quick", Some(240_000))?,
                loaded: num(&a, "loaded", Some(262_144))?, pack: num(&a, "pack", Some(16))?, relayers: num(&a, "relayers", Some(64))?,
                out: get(&a, "out")?.to_string() };
            let url = get(&a, "rpc")?;
            match a.get("sink").map(String::as_str).unwrap_or("rpc") {
                "rpc" => {
                    let sink = net::RpcSink::new(&net::Rpc::new(url), num(&a, "senders", Some(32))?);
                    let r = run::run(&p, &m, url, &sink, &o);
                    sink.drain();
                    r
                }
                "quic" => {
                    let tpu = match a.get("tpu") { Some(t) => t.parse().map_err(|_| format!("--tpu: not host:port: {t}"))?,
                                                    None => tpu_quic(&net::Rpc::new(url))? };
                    let seed = identity_seed(get(&a, "identity")?)?;
                    let sink = quic::QuicSink::new(tpu, &seed, num(&a, "streams", Some(256))?)?;
                    eprintln!("sending over QUIC to {tpu}");
                    let r = run::run(&p, &m, url, &sink, &o);
                    sink.drain();
                    r
                }
                x => Err(format!("--sink must be rpc or quic, not {x}")),
            }
        }
        x => Err(format!("unknown command {x}")),
    }
}

/// The TPU QUIC address of the one node in the cluster (the plan's cluster has a single validator).
fn tpu_quic(rpc: &net::Rpc) -> Result<std::net::SocketAddr, String> {
    let nodes = rpc.call("getClusterNodes", serde_json::json!([]))?;
    let list = nodes.as_array().ok_or("getClusterNodes: not a list")?;
    if list.len() != 1 { return Err(format!("{} nodes in the cluster: pass --tpu for the leader", list.len())); }
    let a = list.first().and_then(|n| n.get("tpuQuic")).and_then(|v| v.as_str()).ok_or("the node has no tpuQuic")?;
    a.parse().map_err(|_| format!("tpuQuic not an address: {a}"))
}

/// The 32-byte secret seed of a Solana keypair file (a JSON array of 64 bytes). Copies are wiped on drop.
fn identity_seed(path: &str) -> Result<zeroize::Zeroizing<[u8; 32]>, String> {
    let text = zeroize::Zeroizing::new(std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?);
    let bytes: zeroize::Zeroizing<Vec<u8>> = zeroize::Zeroizing::new(serde_json::from_str(&text).map_err(|_| format!("{path}: not a keypair file"))?);
    if bytes.len() != 64 { return Err(format!("{path}: not a keypair file")); }
    let mut seed = zeroize::Zeroizing::new([0u8; 32]);
    seed.copy_from_slice(bytes.get(..32).ok_or("short keypair")?);
    Ok(seed)
}
