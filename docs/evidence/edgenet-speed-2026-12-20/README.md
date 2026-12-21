# Edgenet with the faster wallet, 20 December 2026

The same program on edgenet as `../edgenet-2026-12-20/` (sBPF v3, id 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe), the
same ML-DSA-44 fee payer, no ed25519 key anywhere. Only the wallet changed (`../devnet-latency-2026-12-20/`): blockhash
reuse with the repeated-send guard, both views in one round trip, 250 ms polling. No subscription on edgenet.

| | morning (old wallet) | run 1 | run 2 | run 3 |
|---|---|---|---|---|
| transfer, press to final | 5.1 s | 4.6 s | 4.9 s | 4.7 s |
| Memo CPI signed by the account | 5.7 s | 3.8 s | 4.5 s | 4.2 s |

Sizes and compute are unchanged (register 4,128 B, commit 3,988 B, reveal 5,141 B; 11,213, 10,284 and 25,261 CU):
the wallet sends the same instructions, sooner.

- `logs/edge-demo-run{1,2,3}.log`: the raw output of `client/test/edge-demo.mjs`.
- `edge-demo-run{1,2,3}.png`: the same, rendered by `tools/evidence/shot.mjs`.
- `explorer-account-run1.png`: run 1's account on the Solana Explorer (Edgenet), every transaction successful: register
  in block 1,219,161, commit 1,219,166, reveal 1,219,179, then the Memo payment's commit 1,219,188 and reveal 1,219,200.
  Live: explorer.solana.com/address/ER6gjyNnzbtMudjNuyZakFiNnnLQhbUzu3g37tUGJ12P?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com
