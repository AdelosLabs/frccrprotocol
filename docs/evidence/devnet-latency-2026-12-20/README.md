# Where a payment's time goes, devnet, 20 December 2026

Same deployed program, same parameters (8-slot commit window, 2^10 attempts), same Rule D: a credential is released
only when the finalized view that every configured provider agrees on shows the attempt closed with our commitment
in it. Only the wallet's networking changed. Measured from one machine over a paid Helius devnet
endpoint, round trip about 230 ms on a warm connection (700 ms for a new one, TLS included). Each row is the median
of five to seven transfers from `client/test/timeline.mjs`.

| wallet | commit landed | commit to reveal | reveal to final | press to final |
|---|---|---|---|---|
| before: 800 ms polling | 2.35 s | 4.92 s | 1.36 s | 8.27 s |
| 200 ms polling | 2.38 s | 4.10 s | 0.76 s | 7.33 s |
| + blockhash reuse, confirmation by subscription | 2.11 s | 3.47 s | 0.76 s | 6.42 s |
| + both views read in one round trip | 2.00 s | 3.27 s | 0.48 s | **5.71 s** |

One send, traced with `client/test/send-trace.mjs` (warm, medians of ten): fetching a blockhash cost a round trip
(235 ms) and polling quantised confirmation to 250 ms plus a round trip. With a blockhash reused for up to 15 s and a
`signatureSubscribe` racing a slower poll, a send confirms in 1.15 s against 1.6 s before.

## The three changes and why none of them touches safety

1. **Blockhash reuse** (`client/wallet.mjs`, `blockhash`). A confirmed blockhash is good for about 150 blocks; we
   reuse one for at most 15 s. Each transaction still signs its own message. Identical bytes share a signature, so
   any failed, refused or unconfirmed send drops the cached blockhash: a retry never carries the bytes of a
   transaction the cluster has already judged. Found by measurement: the first trace sent the same transfer five
   times and read the first one's status back five times. That was not enough: two deliberate sends of the same
   instructions (the same payment made twice, which an ed25519 session transfer allows, since it has no counter)
   still shared a blockhash and so a signature, and ran once while both reported success. The e2e replay check
   caught it (784383d): the wallet now takes another blockhash before signing anything that would repeat a
   signature it sent in the last 90 s, and `client/test/send-twice.mjs` fails without that and passes with it.
2. **Confirmation by subscription.** Subscribed while the send is in flight; polling continues behind it at one
   second, and a socket that fails, ends or stays silent falls back to polling alone. It only decides how soon we
   learn a transaction confirmed, never whether a credential is released.
3. **Both views in one round trip.** The latest view decides when to commit; only the finalized view decides
   release. Neither decision reads the other view, so reading them in parallel changes no decision.

The wallet's default poll is now 250 ms (about 70 reads per payment).

## What is left, in order of size

- The commit window itself: 8 slots, 3.2 s of the 5.7. Shortening it needs the freezing table recomputed first.
- Round trips from the user to the RPC: a wallet near its provider saves most of the remaining second.
- Commit landing still costs two seconds; the next trace splits the reads before the send from inclusion.

## The commit window, measured

Later the same day, the faster wallet (subscription, 250 ms poll), seven transfers per row, new accounts with each
window length (`DCOM=` in `timeline.mjs`; a per-account parameter, no program change). Logs and screenshots:
`logs/timeline-dcom{8,4,2}.log`, `timeline-dcom{8,4,2}.png`.

| window | commit landed | window to reveal | reveal to final | press to final |
|---|---|---|---|---|
| 8 slots (standard tier) | 2.17 s | 3.38 s | 0.54 s | 6.12 s |
| 4 slots (fast tier) | 1.95 s | 2.27 s | 0.55 s | 4.75 s |
| 2 slots | 2.00 s | 1.73 s | 0.55 s | 4.24 s |

The window does not move the freeze-cost floor (deposits do, `docs/FREEZE-ECONOMICS.md`); it sets how many leaders a
censor must pay per attempt. Below 4 slots one leader's turn covers the window, so a censor that is that leader pays
nothing for the attempt, for half a second saved. The fast tier stays at 4. What is left is commit landing, about 2 s
from this client, mostly round trips to the provider.
