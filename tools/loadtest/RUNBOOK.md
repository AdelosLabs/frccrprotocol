# Load test runbook

The plan is `PLAN.md`. This is how to run it on one test box (Ubuntu, 32 cores or more, NVMe).

## 1. Build

`box-setup.sh` does this section; `box-cluster.sh <run-dir> <program.so> <accounts>` does the genesis and
validator part of section 2 for one run.

    git clone https://github.com/anza-xyz/agave && cd agave && git checkout v4.4.2
    ./cargo build --release --bin agave-validator --bin solana-genesis --bin solana-keygen --bin solana-bench-tps \
        --bin agave-ledger-tool --bin solana
    # the generator, from this repository
    cd frccr/tools/loadtest/frccr-loadgen && cargo build --release

Record `lscpu`, `free -g`, `nvme list` and `uname -r` with the results.

## 2. Accounts and genesis (once per run: every run starts from a fresh ledger)

    L=target/release/frccr-loadgen
    $L seed --out seed.bin                       # throwaway keys for this private cluster only
    $L genesis --seed seed.bin --count 100000 --relayers 64 --out primordial.yaml
    $L prepare --seed seed.bin --count 100000 --program 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe \
        --payments 2 --a-log2 16 [--banded] [--batch 8] --out prep.bin   # about 2 KB per payment; trees are wiped

    solana-genesis --cluster-type development --ledger ledger --bootstrap-validator <identity> <vote> <stake> \
        --primordial-accounts-file primordial.yaml \
        --upgradeable-program 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe BPFLoaderUpgradeab1e11111111111111111111111 \
        frccr_fast.so none
    agave-validator --ledger ledger --identity <identity> --vote-account <vote> --rpc-port 8899 --full-rpc-api \
        --no-wait-for-vote-to-start-leader --enable-rpc-transaction-history ...

`--cluster-type development` activates every feature gate, Alpenglow included; check `solana feature status`
before the first run and record it.

## 3. Runs

    $L run --mode register --rate 5000 --seconds 20 ...        # setup, not measured
    $L run --mode commits   --rate R --seconds 60 --cu-commit 2200 --cu-reveal 6500 --out out/B
    $L run --mode reveals   ...                                --out out/C
    $L run --mode payments  ...                                --out out/D
    $L run --mode pipelined ...                                --out out/E
    $L run --mode payments  (prep made with --batch 8)         --out out/F
    $L run --mode packed --pack 16 --relayers 64 ...           --out out/G   # commits and reveals both packed
    # H: prep made with --payments 1 --falcon 5 (the payment grants a Falcon-512 session; 5 transfers pre-signed)
    $L run --mode payments  ... (the H prep)                   --out out/H-grant   # setup, not measured
    $L run --mode quickpay --cu-quick 240000 ...               --out out/H

Add `--sink quic --identity <validator identity keypair>` to every measured run: transactions go straight to the
TPU over QUIC with the staked identity's stream share (`src/quic.rs`). Without it they go through the RPC's
sendTransaction, which is enough to check a run but may cap ingress. In zsh, write the flags out: a variable
holding several flags is passed as one argument.

Compute limits: set them from `mean_cu_by_kind` in a short run (the generator reports it) plus about 10%. The
scheduler reserves the requested limit against the block, so a loose limit understates capacity. Measured on a
local validator with the Pinocchio build: commit 2,196, banded reveal 5,928, flat reveal 8,700 to 10,900 (both
with the two compute-budget instructions), 8 packed commits 15,468.

Raise `--rate` until payments per second stop rising; that plateau, not the offered rate, is the result.

## 4. Each run gives

`out/<run>/summary.json` (payments per second over the busy span, transactions, bytes and compute per block,
skipped slots, mean compute by kind, press-to-final p50 and p95) and `out/<run>/blocks.csv`, one row per block.
Shreds per slot come from `agave-ledger-tool --ledger ledger slot <slot>`.

## Done on a local validator (20 December 2026)

Every mode above, the QUIC sink with the validator's staked identity, packed reveals and run H (Falcon quick pay:
20 grants through commit and reveal, then 100 of 100 session transfers at 214,239 CU each) ran on a one-node
`solana-test-validator` (Agave 4.4.2), Pinocchio build. Logs in `docs/evidence/checks-2026-12-20/`. What only the
box can give is capacity: the local machine has four cores for the validator, the generator and the follower
together, so its block figures measure the machine.
