#!/usr/bin/env bash
# Stop the validator and watchdog by recorded PID and delete the ledger.
cd "$(dirname "$0")/.."
for f in .watchdog.pid .validator.pid; do [ -f $f ] && kill "$(cat $f)" 2>/dev/null; rm -f $f; done
sleep 3; rm -rf test-ledger; echo down
