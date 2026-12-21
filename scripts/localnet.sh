#!/usr/bin/env bash
# Start a local validator (Agave 4.4.2) with the FR-CCR program loaded, ledger inside the project (git-ignored).
# PROGRAM_SO=programs/frccr-fast/target/deploy/frccr_fast.so loads the Pinocchio build at the same address instead.
# AUTHORITY=<pubkey> makes the program upgradeable by that key (default: none).
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
exec $B/solana-test-validator --reset --quiet --ledger test-ledger --rpc-port 8999 --faucet-port 9909 \
  --dynamic-port-range 9910-9960 --limit-blockstore-size ${BLOCKSTORE_SHREDS:-20000} --upgradeable-program 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe ${PROGRAM_SO:-target/deploy/frccr.so} ${AUTHORITY:-none} \
  ${EXTRA_ARGS:-}
