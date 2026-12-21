//! Sends transactions over QUIC straight to a validator's TPU, the way Agave's own client does: ALPN `solana-tpu`,
//! a self-signed client certificate whose key is an ed25519 identity (the validator reads stake from it, so a
//! staked identity gets the staked share of streams), and one unidirectional stream per transaction.
//!
//! Key exchange prefers hybrid X25519 + ML-KEM-768 (rustls with aws-lc-rs) and falls back to X25519 only when the
//! validator offers nothing else; the transactions are public either way.
//!
//! The server certificate is not checked. Agave's client does the same: validators present self-signed
//! certificates and the TPU accepts only signed transactions, so nothing here needs the server's identity.

use std::net::SocketAddr;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;

use quinn::crypto::rustls::QuicClientConfig;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime};
use rustls::{DigitallySignedStruct, SignatureScheme};
use zeroize::Zeroizing;

use crate::net::Sink;

const ALPN: &[u8] = b"solana-tpu";
/// PKCS#8 v1 header for a raw ed25519 seed (RFC 8410): the 32 seed bytes follow it.
const PKCS8_ED25519: [u8; 16] = [0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20];

#[derive(Debug)]
struct SkipServerVerification(Arc<rustls::crypto::CryptoProvider>);

impl ServerCertVerifier for SkipServerVerification {
    fn verify_server_cert(&self, _: &CertificateDer<'_>, _: &[CertificateDer<'_>], _: &ServerName<'_>, _: &[u8],
                          _: UnixTime) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }
    fn verify_tls12_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct)
                              -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls12_signature(m, c, d, &self.0.signature_verification_algorithms)
    }
    fn verify_tls13_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct)
                              -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(m, c, d, &self.0.signature_verification_algorithms)
    }
    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.0.signature_verification_algorithms.supported_schemes()
    }
}

/// A client certificate for the identity whose 32-byte seed is given. The seed's PKCS#8 copy is wiped on drop.
fn client_cert(seed: &[u8; 32]) -> Result<(CertificateDer<'static>, PrivateKeyDer<'static>), String> {
    let mut der = Zeroizing::new(Vec::with_capacity(48));
    der.extend_from_slice(&PKCS8_ED25519);
    der.extend_from_slice(seed);
    let key_der = PrivatePkcs8KeyDer::from(der.to_vec());
    let kp = rcgen::KeyPair::from_pkcs8_der_and_sign_algo(&key_der, &rcgen::PKCS_ED25519).map_err(|e| e.to_string())?;
    let mut params = rcgen::CertificateParams::new(vec!["localhost".into()]).map_err(|e| e.to_string())?;
    params.distinguished_name = rcgen::DistinguishedName::new();
    let cert = params.self_signed(&kp).map_err(|e| e.to_string())?;
    Ok((cert.der().clone(), PrivateKeyDer::Pkcs8(key_der)))
}

pub struct QuicSink {
    tx: Mutex<Option<mpsc::SyncSender<Vec<u8>>>>,
    sent: Arc<AtomicU64>,
    failed: Arc<AtomicU64>,
    worker: Mutex<Option<std::thread::JoinHandle<()>>>,
}

impl QuicSink {
    /// `seed` is the identity's secret seed; `streams` caps the streams open at once.
    pub fn new(tpu: SocketAddr, seed: &[u8; 32], streams: usize) -> Result<Self, String> {
        let provider = Arc::new(rustls::crypto::aws_lc_rs::default_provider());
        let (cert, key) = client_cert(seed)?;
        let mut tls = rustls::ClientConfig::builder_with_provider(provider.clone())
            .with_protocol_versions(&[&rustls::version::TLS13]).map_err(|e| e.to_string())?
            .dangerous().with_custom_certificate_verifier(Arc::new(SkipServerVerification(provider)))
            .with_client_auth_cert(vec![cert], key).map_err(|e| e.to_string())?;
        tls.alpn_protocols = vec![ALPN.to_vec()];
        let mut cfg = quinn::ClientConfig::new(Arc::new(QuicClientConfig::try_from(tls).map_err(|e| e.to_string())?));
        let mut tr = quinn::TransportConfig::default();
        tr.keep_alive_interval(Some(Duration::from_secs(1)));
        tr.max_idle_timeout(Some(Duration::from_secs(10).try_into().map_err(|e| format!("{e}"))?));
        cfg.transport_config(Arc::new(tr));

        let (tx, rx) = mpsc::sync_channel::<Vec<u8>>(65_536);
        let (sent, failed) = (Arc::new(AtomicU64::new(0)), Arc::new(AtomicU64::new(0)));
        let (s2, f2) = (sent.clone(), failed.clone());
        let (ready_tx, ready_rx) = mpsc::channel::<Result<(), String>>();
        let worker = std::thread::spawn(move || {
            let rt = match tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build() {
                Ok(r) => r,
                Err(e) => { let _ = ready_tx.send(Err(e.to_string())); return; }
            };
            rt.block_on(async move {
                let ep = match quinn::Endpoint::client("0.0.0.0:0".parse().unwrap_or(SocketAddr::from(([0, 0, 0, 0], 0)))) {
                    Ok(mut ep) => { ep.set_default_client_config(cfg); ep }
                    Err(e) => { let _ = ready_tx.send(Err(e.to_string())); return; }
                };
                let conn = match ep.connect(tpu, "localhost") {
                    Ok(c) => match c.await { Ok(c) => c, Err(e) => { let _ = ready_tx.send(Err(format!("QUIC connect: {e}"))); return; } },
                    Err(e) => { let _ = ready_tx.send(Err(format!("QUIC connect: {e}"))); return; }
                };
                let _ = ready_tx.send(Ok(()));
                let limit = Arc::new(tokio::sync::Semaphore::new(streams.max(1)));
                let mut tasks = tokio::task::JoinSet::new();
                // the blocking receiver is read on a blocking thread and handed over a tokio channel
                let (atx, mut arx) = tokio::sync::mpsc::channel::<Vec<u8>>(4096);
                let feeder = tokio::task::spawn_blocking(move || {
                    while let Ok(w) = rx.recv() { if atx.blocking_send(w).is_err() { break; } }
                });
                while let Some(wire) = arx.recv().await {
                    let Ok(permit) = limit.clone().acquire_owned().await else { break };
                    let (c, s, f) = (conn.clone(), s2.clone(), f2.clone());
                    tasks.spawn(async move {
                        let ok = async {
                            let mut st = c.open_uni().await.ok()?;
                            st.write_all(&wire).await.ok()?;
                            st.finish().ok()
                        }.await.is_some();
                        if ok { s.fetch_add(1, Ordering::Relaxed); } else { f.fetch_add(1, Ordering::Relaxed); }
                        drop(permit);
                    });
                    while tasks.try_join_next().is_some() {}
                }
                while tasks.join_next().await.is_some() {}
                let _ = feeder.await;
                conn.close(0u32.into(), b"done");
                ep.wait_idle().await;
            });
        });
        ready_rx.recv_timeout(Duration::from_secs(15)).map_err(|_| "QUIC: no handshake in 15 s".to_string())??;
        Ok(Self { tx: Mutex::new(Some(tx)), sent, failed, worker: Mutex::new(Some(worker)) })
    }

    /// Stops taking transactions and waits for the ones in flight.
    pub fn drain(&self) {
        if let Ok(mut t) = self.tx.lock() { t.take(); }
        if let Ok(mut w) = self.worker.lock() { if let Some(h) = w.take() { let _ = h.join(); } }
    }
}

impl Sink for QuicSink {
    fn submit(&self, wire: Vec<u8>) {
        let ok = self.tx.lock().ok().and_then(|t| t.as_ref().map(|t| t.send(wire).is_ok())).unwrap_or(false);
        if !ok { self.failed.fetch_add(1, Ordering::Relaxed); }
    }
    fn sent(&self) -> u64 { self.sent.load(Ordering::Relaxed) }
    fn failed(&self) -> u64 { self.failed.load(Ordering::Relaxed) }
}
