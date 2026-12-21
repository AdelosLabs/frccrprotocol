#!/usr/bin/env bash
# CLI end to end on a local validator: init, protect a freshly deployed program, upgrade it through FR-CCR, call it.
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
$B/solana-keygen new --no-bip39-passphrase --silent -o "$T/payer.json" >/dev/null
U=http://127.0.0.1:8999
$B/solana airdrop 20 "$($B/solana-keygen pubkey "$T/payer.json")" -u $U >/dev/null
$B/solana program deploy target/demo/v1.so --program-id keys/demo-keypair.json -u $U --keypair "$T/payer.json" >/dev/null
P=$($B/solana-keygen pubkey keys/demo-keypair.json)
C="node client/cli.mjs --cluster localnet --payer $T/payer.json --keys $T/keys --name t"
$C init
$C protect "$P" --yes
$C status | head -6
$C upgrade "$P" target/demo/v2.so
$B/solana program show "$P" -u $U | grep -E "Authority|Last Deployed"
