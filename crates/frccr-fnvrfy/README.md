# frccr-fnvrfy

FN-DSA-512 (Falcon-512) verification sized for the Solana VM. Gives the answers of fn-dsa-vrfy 0.4.0 at a fraction of the compute.

Part of FR-CCR, a protocol for Solana accounts that answer only to a hash: no ed25519 key and no lattice key stands
behind the account, so a quantum computer that breaks signatures has nothing to break. The specification, the proofs
(Tamarin, EasyCrypt, Isabelle/HOL, Lean 4, Kani) and the test vectors live in the repository:
https://github.com/AdelosLabs/frccrprotocol

The JavaScript SDK is the `@adeloslabs/frccr` npm package.

**Prototype, not audited.** The checks so far are automated: proofs, property tests, fuzzing and the vectors.

Apache-2.0. Adelos Labs.
