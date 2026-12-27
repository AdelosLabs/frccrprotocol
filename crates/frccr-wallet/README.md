# frccr-wallet

The FR-CCR stateless wallet's decision logic (Rules D and D2) with no I/O: give it the latest and finalized account views, get back commit, wait, reveal or done. Runs natively and in WebAssembly.

Part of FR-CCR, a protocol for Solana accounts that answer only to a hash: no ed25519 key and no lattice key stands
behind the account, so a quantum computer that breaks signatures has nothing to break. The specification, the proofs
(Tamarin, EasyCrypt, Isabelle/HOL, Lean 4, Kani) and the test vectors live in the repository:
https://github.com/AdelosLabs/frccrprotocol

The JavaScript SDK is the `@adeloslabs/frccr` npm package.

**Prototype, not audited.** The checks so far are automated: proofs, property tests, fuzzing and the vectors.

Apache-2.0. Adelos Labs.
