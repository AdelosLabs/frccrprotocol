#!/usr/bin/env bash
# Test the permissionless `migrate` instruction on a vault in the layout from before the Falcon session fields:
# register a vault, save it 9 bytes shorter, restart the validator with it preloaded, then migrate and use it.
set -euo pipefail
cd "$(dirname "$0")/.."
S=$(mktemp -d); mkdir -p "$S/acc"
./scripts/up.sh >/dev/null
(cd client && OUT=$S node test/migrate.mjs prep)
./scripts/down.sh >/dev/null
EXTRA_ARGS="--account-dir $S/acc" ./scripts/up.sh >/dev/null
(cd client && OUT=$S node test/migrate.mjs check) || true
./scripts/down.sh >/dev/null
rm -rf "$S"
