# Devnet after the upgrade, 21 December 2026

The measurements below were taken on the verified build 93fe92ba: the guard, hash-only quick pay and the larger action
limit. Later on 21 December devnet was upgraded, through the upgrader, to the verified build b041715b, which this
repository rebuilds to the same hash (`scripts/verified-build.sh`). It behaves the same; guard blocks G1, G2, G8 and G9
passed again against it, 19 of 19.
All 30 FR-CCR accounts on devnet were migrated to the 1,965-byte layout. Measured from one machine over a paid
Helius devnet endpoint, round trip about 230 ms.

## The guard suite: 36 of 36

`client/test/guard.mjs` against devnet, paid from a key (devnet has no airdrops):
`RPC=<devnet> PAYER=~/.config/solana/id.json FUND=0.5 node test/guard.mjs`. Log: `guard-36.log`. The accounts carry
the local tag, whose 30-slot recovery wait the heir scenarios need; under the devnet tag the wait is 1,512,000 slots.

## Sealed sends (commit, close, reveal)

`client/test/timeline.mjs`, seven transfers each, medians, from the press to final:

| commit window | commit landed | window to reveal | reveal to final | press to final |
|---|---|---|---|---|
| 8 slots | 2.03 s | 3.31 s | 0.48 s | **5.75 s** |
| 4 slots | 1.89 s | 2.14 s | 0.49 s | **4.62 s** |

On 20 December the same measurement gave 6.1 s and 4.8 s. Log: `timeline.log`.

## Hash-only quick pay

`client/test/quickpay-latency.mjs`: a Winternitz session, then seven payments of 0.001 SOL, each one transaction.
Median: confirmed 1.63 s, **final 1.90 s** after the press. 111,936 compute units a payment. Log: `quickpay.log`.

Building the session's one-time key tree (1,024 keys) takes about 30 s in the JavaScript client and 0.41 s in the Rust
engine Tern uses (`cargo run --release -p frccr-core --example wots_time`). The engine builds it once a session.
