# frccr-engine

FR-CCR for native hosts: multi-provider RPC, transaction building and the commit, wait, reveal loop around frccr-wallet.

Part of FR-CCR, a protocol for Solana accounts that answer only to a hash: no ed25519 key and no lattice key stands
behind the account, so a quantum computer that breaks signatures has nothing to break. The specification, the proofs
(Tamarin, EasyCrypt, Isabelle/HOL, Lean 4, Kani) and the test vectors live in the repository:
https://github.com/AdelosLabs/frccrprotocol

The JavaScript SDK is the `@adeloslabs/frccr` npm package.

**Prototype, not audited.** The checks so far are automated: proofs, property tests, fuzzing and the vectors.

Apache-2.0. Adelos Labs.
