# Checks on the banded tree and the wallet, 20 December 2026

Each log is the raw output of the command, rerun with output saved; each PNG renders it (`tools/evidence/shot.mjs`).

| file | what it shows |
|---|---|
| `isabelle-banded` | `proofs/isabelle/banded` builds clean from scratch (`-c`), no `sorry`: binding for every band attempt and the tail, and the broken twin |
| `fuzz-banded-60s` | one minute of libFuzzer on the banded verifier from the saved corpus (the first full run: 378,112 executions, no failures) |
| `send-twice-devnet` | the repeated-payment regression on devnet: two signatures, the recipient holds 2,000,000 lamports |
| `loadgen-local-flat-pipelined` | the load generator, pipelined payments on a local validator: 78 of 78, flat tree |
| `loadgen-local-banded-reveals` | reveals-only burst: all 40 reveals in one block, banded tree |

Local-validator press-to-final times in the generator logs are the test validator's slow finality (about 32 slots),
not the protocol's; measured latencies are in `../devnet-latency-2026-12-20/` and `../edgenet-speed-2026-12-20/`.

## Packed reveals (local validator, Pinocchio build, banded tree)

40 accounts, commits packed 8 to a transaction, then reveals packed as many to a relayer transaction as fit in
4,096 bytes. 40 of 40 payments completed, none failed. Eight reveals fit (3,970 bytes); a ninth does not.
45,030 compute units per packed reveal, about 5,630 a payment against 5,928 for a reveal sent alone. Up to 16
payments finished in one block. Log `logs/loadgen-local-banded-packed-reveals.log`, picture
`loadgen-local-banded-packed-reveals.png`.

## Sending over QUIC (local validator, banded tree, 2^16 attempts)

`--sink quic --identity <validator keypair>`: transactions go straight to the validator's TPU over QUIC, one stream
each, with a client certificate made from the validator's staked identity, as the box runs will. Key exchange
offers hybrid X25519 + ML-KEM-768 first (rustls with aws-lc-rs); which one the validator picked is not recorded.
40 of 40 accounts registered and 40 of 40 payments completed; 80 transactions sent, none failed. Commit 2,196 CU,
banded reveal 5,928. Log `logs/loadgen-local-banded-quic-payments.log`, picture `loadgen-local-banded-quic-payments.png`.

## Tamarin, run on this machine

Tamarin 1.12.0 and Maude 3.5.1 (release archives, SHA-256 checked against the published digests) on
`proofs/frccr.spthy`. The ledger model proves all five lemmas (executable, no_forgery, one_action_per_attempt,
at_most_once, collision_both_execute) and each of the six weakened designs is attacked on the lemma it breaks, the
same results as the earlier run in `proofs/out/`. About a second per model. The audit now runs this step:
`logs/tamarin-audit-step.log`, `tamarin-audit-step.png`; full prover output per model in `logs/tamarin/`, the
base model's in `tamarin-base-full.png`.

## EasyCrypt, run on this machine

EasyCrypt's official test image, tag r2026.10, with its provers, run offline with the proofs mounted read-only
(`scripts/ec-check.sh`). All 14 files check, `Protocol.ec` (the composed bound) included, with no admitted step, in
149 s on four cores. The audit now runs this step whenever the image is present. Summary
`logs/easycrypt-summary.log`, `easycrypt-summary.png`; raw prover output `logs/easycrypt-all.log`.

## Run H: Falcon quick pay (local validator, Pinocchio build, QUIC)

20 accounts, banded tree with 2^16 attempts. Each account's one payment grants a Falcon-512 session key through
commit and reveal (20 of 20; reveal 5,729 CU). Five transfers per account were signed before the clock started,
counter k on transfer k, the key derived as the wallet derives it. All sent over QUIC with the validator's staked
identity: 100 of 100 transfers landed, none failed, 214,239 CU each (the paper reports 209,000 to 219,000 for the
Pinocchio build). 20 transfers landed in one block, the most this run allows (each account's transfers go one at
a time). Press to final here reflects the local validator's slow finality, not the protocol. Log
`logs/loadgen-local-run-h-quickpay.log`, picture `loadgen-local-run-h-quickpay.png`.
