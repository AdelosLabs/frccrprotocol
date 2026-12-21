#!/usr/bin/env bash
# Start the local validator and its disk watchdog, recording PIDs so they can be stopped without pattern matching.
cd "$(dirname "$0")/.."
L=${LOGDIR:-/tmp}
rm -rf test-ledger
./scripts/localnet.sh > "$L/frccr-validator.log" 2>&1 & echo $! > .validator.pid
./scripts/watchdog.sh ${WATCH_MB:-700} > "$L/frccr-watchdog.log" 2>&1 & echo $! > .watchdog.pid
for k in $(seq 1 45); do
  curl -s -X POST -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' http://127.0.0.1:8999 | grep -q ok && { echo up; exit 0; }
  sleep 2
done
echo "validator did not start"; exit 1
