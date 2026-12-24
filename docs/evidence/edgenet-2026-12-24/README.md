# FR-CCR on edgenet with a post-quantum fee payer, 24 December 2026

Edgenet was reset after 22 December; its transactions before 24 December no longer resolve. Devnet's still do, and the
24 December runs are the current edgenet evidence.

The program is the verifiable build of commit afbef9f (executable hash e7a819cf..., docs/GUARD.md section 8), deployed
fresh on 24 December. Its upgrade authority is the ed25519 key that deployed it, not the upgrader (section 8).
Transactions are v2 (SIMD-0759) and the fee payer is an ML-DSA-44 typed signer (@solana/kit
8.7.0-experimental-20261218140548), so no ed25519 key signs anything. Edgenet transaction ids are hex.

## One account (client/test/edge-demo.mjs, run-edge-demo.log)

Fee payer 4VnT5Gmrj9467vj625Fp2g81TuRCEPEM66EQnX2Qa3Nt, account BCPYnaYb5NzoSNUpeHkhrLRTJTs8uvfdTgvvMUGUcCyF.

| step | bytes | compute units | transaction |
|---|---|---|---|
| register | 4,128 | 11,302 | db50b1f07f0b612c2ff90795b5e077f99d2d8e2ad8e56e42628f7a44b94107e1 |
| commit | 3,988 | 10,650 | e0e3cbffb97ee41049d00ec38aa0fafcb89f23f23824bd90362724fafd4b4e82 |
| reveal, lamport transfer | 5,141 | 26,482 | c261f6d824a4ed1228e19a6f5fe4a5f194e0efc44104a864e19aa056a6aeb7e8 |
| commit | 3,988 | 10,650 | 763558ee0103aad4da1225ddebc6289ad511fe5e599916b90c37931caf728d79 |
| reveal, Memo CPI signed by the account | 5,229 | 63,276 | 359bd3787985a4c0d7801971b188f74aa9e9abedcdb6ef31105ffc716e3cdead |

The transfer was final 4.6 s after the request and the Memo CPI 3.8 s (8-slot commit window). All five are finalized
with no error (`getSignaturesForAddress` on the account). Compute units rose slightly from 20 December (10,284 and
25,261 for commit and reveal) because this build carries the guard's call checks.

## Three accounts, one payer (client/test/edge-pack.mjs, K=3, run-edge-pack.log)

| transaction | bytes | compute units |
|---|---|---|
| 3 commits | 4,204 | 31,950 |
| 3 reveals | 7,471 | 79,446 |

One ML-DSA-44 signature is shared by three accounts per transaction: 3,892 bytes and 37,132 CU per payment. The three
accounts (7DHnzHKVB88wqcLLjpGHkPV6ZgCTWL1zuWwHa3zBedS9, 5oKvS6MTAdeMY54bxfQQEZSnVcPfcD6f8pQhcjustYnc,
7oVhS9qegJRJz3JwkgYqb2NVCPfnCy4iZhkTopxe48w4) each moved to attempt 1. The packed reveal took 43.7 s for all three,
far slower than the single account; this run did not find out why, so treat that figure as unexplained.
