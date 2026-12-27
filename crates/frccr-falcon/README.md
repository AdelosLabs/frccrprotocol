# frccr-falcon

Falcon-512 session keys for FR-CCR accounts, derived from the owner's key so every device rebuilds the same one.

Part of FR-CCR, a protocol for Solana accounts that answer only to a hash: no ed25519 key and no lattice key stands
behind the account, so a quantum computer that breaks signatures has nothing to break. Falcon session keys are the one exception, by design: they spend only within a cap and an expiry the account itself grants through a hash-checked action, and the account still answers only to the hash. The specification, the proofs
(Tamarin, EasyCrypt, Isabelle/HOL, Lean 4, Kani) and the test vectors live in the repository:
https://github.com/AdelosLabs/frccrprotocol

The JavaScript SDK is the `@adeloslabs/frccr` npm package.

**Prototype, not audited.** The checks so far are automated: proofs, property tests, fuzzing and the vectors.

Apache-2.0. Adelos Labs.
