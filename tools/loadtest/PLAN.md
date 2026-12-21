# FR-CCR load test

What it answers: how many FR-CCR payments a Solana block can hold, measured, next to ordinary ed25519 transfers on
the same machine. Every figure published from it comes with these scripts and the machine's description.

## Cluster

- Agave 4.4.2 built from source on the test box, release profile. One bootstrap validator from `solana-genesis`
  (not `solana-test-validator`), default block limits, 400 ms slots. Record CPU model, cores, RAM, NVMe.
- The FR-CCR program (Pinocchio build, sBPF v3, the same `.so` the repository builds) loaded at genesis at its
  devnet address.
- A second pass with block limits raised, only if Anza publishes the limits its own post-quantum figures used.

## Accounts

- 100,000 fee payers funded at genesis.
- 100,000 FR-CCR accounts registered through the real `register` instruction in a setup phase (no hand-written
  account bytes), each with its own key. Production parameters: 2^16 attempts, 384-bit values, both tree shapes.
- Trees are built once per account before the runs (native Rust, about 0.17 s each, about 1.5 hours on 32 threads).

## Generator

Rust, transactions built and signed before the clock starts, sent over QUIC straight to the leader's TPU. No RPC
send, no JavaScript. A reveal is released only when its commitment's window has closed in a finalized block, as a
real wallet must.

## Runs, 150 full slots each

| run | what |
|---|---|
| A | ed25519 transfers with `solana-bench-tps`: the calibration against a known figure |
| B | commits only |
| C | reveals only, after a pre-commit phase, inside the reveal window |
| D | steady payments: commit then reveal, per account |
| E | pipelined: each reveal carries the next commit |
| F | batches of 8 transfers per reveal |
| G | packed: one payer, many accounts' commits per transaction, then their reveals |
| H | Quick pay (Falcon-512 session key), reported separately: it is lattice-authorised |

B to G run twice, flat tree and banded tree.

## Report, per run

Payments per second; transactions and bytes per block; data shreds per slot; block compute used (from
`agave-ledger-tool`); skipped slots; p50 and p95 from request to final; and the ratio to run A on the same machine,
since Anza's own post-quantum signers cannot be run here.
