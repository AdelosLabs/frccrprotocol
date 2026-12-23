//! FR-CCR engine for native hosts (desktop and Android): the I/O around `frccr-wallet`.
//!
//! `frccr-wallet` decides; this crate fetches what it needs from Solana providers and turns its decisions into signed
//! transactions. It adds no hashing of its own: every value derived from a key comes from `frccr-core`.
//!
//! - `sol`: addresses, program-derived addresses, legacy messages and signatures;
//! - `rpc`: JSON-RPC to providers, with errors that never contain a provider URL;
//! - `ix`: the FR-CCR program's instructions;
//! - `engine`: the commit, wait and reveal loop;
//! - `tokens`: SPL token holdings and sends;
//! - `swap`: Jupiter routes as one bound action.
//!
//! Replies from providers are untrusted. The crate denies `unsafe`, `unwrap` and unchecked indexing so that no reply
//! can make it panic, and narrowing casts so that no length is silently cut.

#![forbid(unsafe_code)]
#![deny(clippy::unwrap_used, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::panic,
        clippy::print_stdout, clippy::print_stderr, clippy::dbg_macro, clippy::todo, clippy::unimplemented)]
#![cfg_attr(test, allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic))]

pub mod engine;
pub mod history;
pub mod ix;
pub mod rpc;
pub mod sol;
pub mod swap;
pub mod tokens;

pub use engine::{enroll, on_our_keys, TAKEN, Burn, Engine, GuardInfo, Live, Options, Outcome, Providers, Request, SessionKey, Status, Step};
pub use frccr_wallet::{SCHEME_ED25519, SCHEME_FALCON512, SCHEME_WOTS};
