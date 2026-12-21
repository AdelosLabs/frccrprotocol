# FR-CCR on Solana edgenet, 20 December 2026

Edgenet (edgenet.solana.com, Agave 5.0.0-alpha.2) runs v2 transactions (SIMD-0759) with typed signers and
8,192-byte transactions (SIMD-0742). The FR-CCR program was deployed there under its devnet id
678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe, from the same sBPF v3 build as devnet.

The fee payer in every transaction below is an ML-DSA-44 key (FIPS 204, via @noble/post-quantum 0.8.0) wrapped
as a typed signer with @solana/kit 8.7.0-experimental-20261218140548. No ed25519 key signs anything: the account's
authority is the hash-only commit and reveal, and the payer is post-quantum.

## One account (client/test/edge-demo.mjs)

| step | bytes | compute units |
|---|---|---|
| register | 4,128 | 12,713 |
| commit | 3,988 | 10,284 |
| reveal, lamport transfer | 5,141 | 25,261 |
| reveal, Memo CPI signed by the account | 5,229 | 61,963 |

The transfer was final 5.1 s after the request and the Memo CPI 5.7 s (8-slot commit window). 3,734 bytes of each
transaction is the ML-DSA-44 typed signature (scheme, bump, 1,312-byte key, 2,420-byte signature); the reveal itself
is about 1.4 kB.

## Three accounts, one payer (client/test/edge-pack.mjs, K=3)

| transaction | bytes | compute units |
|---|---|---|
| 3 commits | 4,204 | 30,852 |
| 3 reveals | 7,471 | 75,783 |

About 3.9 kB and 35.5k CU a payment. Each extra commit adds about 108 bytes, so a commit transaction can carry
about 40; three reveals is the ceiling at 8,192 bytes (a fourth needs about 8.7 kB). The wall time of that run
(47.6 s) is the test harness stepping three wallets with a slow poll, not protocol latency.

Client fix found on the way: commits ignored the wallet's transaction version, so a typed fee payer could not sign
them. They now go out as v2 when the wallet runs v2 (client/wallet.mjs).
