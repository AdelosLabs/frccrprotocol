#!/usr/bin/env bash
# Run the e2e suite in batches on fresh ledgers (the local ledger grows fast on this machine).
cd "$(dirname "$0")/.."
L=${LOGDIR:-/tmp}
./scripts/build-wasm.sh >/dev/null || { echo "wasm build failed"; exit 1; }
for spec in "js:S11,S12,S7" "wasm:S11,S12" "js:S1,S5,S6" "js:S10,S8,S2,S4"; do
  W=${spec%%:*}; O=${spec#*:}
  WATCH_MB=1300 LOGDIR=$L ./scripts/up.sh >/dev/null || { echo "validator failed"; continue; }
  echo "== wallet=$W scenarios=$O"
  (cd client && WALLET=$W ONLY=$O RPC=http://127.0.0.1:8999 timeout 1500 node test/e2e.mjs 2>&1 | grep -E 'PASS|FAIL|passed|Error')
  ./scripts/down.sh >/dev/null
done
