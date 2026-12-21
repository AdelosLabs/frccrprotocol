#!/usr/bin/env bash
# A fresh single-validator cluster for one run: keys, genesis with the run's accounts and the FR-CCR program, then
# the validator. Every run starts here, so no run inherits another's accounts or windows.
#   box-cluster.sh <run-dir> <program.so> <accounts>     (stop it with: kill $(cat <run-dir>/validator.pid))
set -euo pipefail
RUN=$1; SO=$2; N=$3
B=~/lt/agave/target/release
L=$(cd "$(dirname "$0")" && pwd)/frccr-loadgen/target/release/frccr-loadgen
PROGRAM=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe
mkdir -p "$RUN" && cd "$RUN"
for k in identity vote stake faucet; do [ -f $k.json ] || $B/solana-keygen new --no-passphrase --silent -o $k.json; done
[ -f seed.bin ] || $L seed --out seed.bin
$L genesis --seed seed.bin --count "$N" --relayers 64 --out primordial.yaml
rm -rf ledger
$B/solana-genesis --ledger ledger --cluster-type development \
  --bootstrap-validator "$($B/solana-keygen pubkey identity.json)" "$($B/solana-keygen pubkey vote.json)" \
                        "$($B/solana-keygen pubkey stake.json)" \
  --bootstrap-validator-lamports 500000000000000 --bootstrap-validator-stake-lamports 1000000000000000 \
  --faucet-pubkey faucet.json --faucet-lamports 500000000000000000 \
  --primordial-accounts-file primordial.yaml \
  --upgradeable-program $PROGRAM BPFLoaderUpgradeab1e11111111111111111111111 "$SO" none > genesis.log
nohup $B/agave-validator --identity identity.json --vote-account vote.json --ledger ledger \
  --rpc-port 8899 --full-rpc-api --enable-rpc-transaction-history --rpc-threads 32 \
  --gossip-port 8001 --dynamic-port-range 8002-8040 --allow-private-addr --no-wait-for-vote-to-start-leader \
  --limit-ledger-size 50000000 --log validator.log > /dev/null 2>&1 &
echo $! > validator.pid
for k in $(seq 1 120); do
  curl -s -X POST -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' \
    http://127.0.0.1:8899 | grep -q ok && { echo "up after ${k}s, pid $(cat validator.pid)"; exit 0; }
  sleep 1
done
echo "validator did not come up; see $RUN/validator.log"; exit 1
