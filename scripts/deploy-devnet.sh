#!/usr/bin/env bash
# Deploy the FR-CCR prototype to Solana devnet (sBPF v3, Agave 4.4.2). Needs the upgrade authority.
# Needs the default keypair (~/.config/solana/id.json) funded with about 1.5 SOL; program rent is about 1.3 SOL and the
# upload buffer is returned after. The RPC URL comes from FRCCR_RPC and is never printed.
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
U="${FRCCR_RPC:?set FRCCR_RPC to a devnet RPC URL}"
mask() { sed "s/$K/***/g"; }
ID=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe

[ "$($B/solana-keygen pubkey keys/frccr-keypair.json)" = "$ID" ] || { echo "keys/frccr-keypair.json is not $ID"; exit 1; }
echo "== building"
PATH=$B:$PATH $B/cargo-build-sbf --arch v3 --manifest-path programs/frccr/Cargo.toml -- --offline 2>&1 | grep -iE '^error|stack|overflow|Finished' || true
cp keys/frccr-keypair.json target/deploy/frccr-keypair.json
echo "== deploying (balance $($B/solana balance -u "$U" 2>&1 | mask))"
$B/solana program deploy target/deploy/frccr.so --program-id keys/frccr-keypair.json -u "$U" 2>&1 | mask | tail -2
echo "== done (balance $($B/solana balance -u "$U" 2>&1 | mask))"
echo "https://explorer.solana.com/address/$ID?cluster=devnet"
# a failed upload leaves a buffer holding SOL: recover it with  solana program close --buffers
