# Edgenet timings, 21 December 2026

Edgenet (edgenet.solana.com) runs Alpenglow with fast finality and the guard build of FR-CCR (upgraded 21 December,
`../edgenet-guard-2026-12-21`). The fee payer here is an ed25519 key; with an ML-DSA-44 payer see
`../edgenet-2026-12-20`. Seven payments each, medians, from the press.

| what | confirmed | final |
|---|---|---|
| hash-only quick pay (one transaction) | 0.38 s | **0.55 s** |
| sealed send, 8-slot commit window | | **3.43 s** |
| sealed send, 4-slot commit window | | **2.84 s** |

Sealed send breakdown (8 / 4 slots): commit landed 0.75 / 0.98 s, window to reveal 2.34 / 1.52 s, reveal to final
0.39 / 0.39 s. Logs: `quickpay.log`, `timeline.log`.
