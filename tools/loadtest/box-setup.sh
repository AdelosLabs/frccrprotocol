#!/usr/bin/env bash
# One-time setup of the load-test box: toolchain, Agave v4.4.2 from source, the generator. Idempotent; run as the
# box's user from the copied repository (tools/loadtest/box-setup.sh). Records the machine for the results.
set -euo pipefail
cd "$(dirname "$0")/../.."
REPO=$PWD
mkdir -p ~/lt && cd ~/lt
{ date -u; uname -a; lscpu | sed -n '1,20p'; free -g; lsblk -d -o NAME,SIZE,MODEL; } > machine.txt
command -v cargo >/dev/null || { curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal; }
. "$HOME/.cargo/env"
sudo apt-get update -qq && sudo apt-get install -y -qq build-essential pkg-config libssl-dev libudev-dev clang cmake \
  protobuf-compiler libclang-dev >/dev/null
[ -d agave ] || git clone --depth 1 --branch v4.4.2 https://github.com/anza-xyz/agave
( cd agave && ./cargo build --release --bin agave-validator --bin solana-genesis --bin solana-keygen \
    --bin solana-bench-tps --bin agave-ledger-tool --bin solana )
( cd "$REPO/tools/loadtest/frccr-loadgen" && cargo build --release )
echo "built: ~/lt/agave/target/release and $REPO/tools/loadtest/frccr-loadgen/target/release/frccr-loadgen"
