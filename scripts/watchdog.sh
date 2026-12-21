#!/usr/bin/env bash
# Stop the local validator if its ledger grows past a limit (this machine's disk is nearly full).
cd "$(dirname "$0")/.." && LIM_MB=${1:-700}
while sleep 5; do
  [ -f .validator.pid ] && kill -0 "$(cat .validator.pid)" 2>/dev/null || exit 0
  s=$(du -sm test-ledger 2>/dev/null | cut -f1)
  if [ "${s:-0}" -gt "$LIM_MB" ]; then kill "$(cat .validator.pid)"; echo "ledger ${s}MB > ${LIM_MB}MB: validator stopped"; exit 1; fi
done
