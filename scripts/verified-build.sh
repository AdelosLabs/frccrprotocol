#!/usr/bin/env bash
# Reproducible builds of the FR-CCR program and of the upgrader (programs/upgrader) inside Solana's official
# verifiable-build image, from a clean export of the committed source. Prints both executable hashes and compares them
# with devnet. Outputs: target/verifiable/frccr.so and target/verifiable/frccr_upgrader.so.
#   bash scripts/verified-build.sh            build and compare
#   bash scripts/verified-build.sh --deploy   also upgrade FR-CCR on devnet to exactly this binary, through the upgrader
#                                             (needs scripts/upgrader-devnet.sh run once)
# Anyone can rebuild from the repository and get the same hash (see docs/VERIFY.md).
set -euo pipefail
cd "$(dirname "$0")/.."
IMAGE=solanafoundation/solana-verifiable-build:4.4.2
ID=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe
UPG=9vapdFp88d5S5CCRfXsuCZnDgrceMPsXY6LyevL2ZdCS
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
U="${FRCCR_RPC:?set FRCCR_RPC to a devnet RPC URL}"
K="${U##*api-key=}"; K="${K%%&*}"
mask() { sed "s/$K/***/g"; }

[ -z "$(git status --porcelain -- crates programs Cargo.toml Cargo.lock rust-toolchain.toml)" ] || { echo "uncommitted changes: commit first, the build uses the committed source"; exit 1; }
echo "building commit $(git rev-parse --short HEAD) in $IMAGE"
W=$(mktemp -d ~/frccr-verify.XXXX)
cleanup() { docker run --rm -v "$W":/v "$IMAGE" rm -rf /v/src >/dev/null 2>&1 || true; rm -rf "$W"; }
trap cleanup EXIT
mkdir -p "$W/src"
git archive HEAD Cargo.toml Cargo.lock rust-toolchain.toml crates programs | tar -x -C "$W/src"
# the wallet app is not part of the build (nor of the public repository): drop it from the workspace exactly as the
# public export does, and prune its entries from the lockfile without changing any version, so a rebuild from the
# public repository gives the same hash
(cd "$W/src" && CARGO_TARGET_DIR="$W/meta" cargo metadata --format-version 1 --offline >/dev/null)
(cd "$W/src" && solana-verify build --base-image "$IMAGE" --arch v3 --library-name frccr 2>&1 | grep -E 'Finished building|^Error|error\[' || true)
# the upgrader is a standalone crate with its own lockfile, built the same way in its own directory
(cd "$W/src/programs/upgrader" && solana-verify build --base-image "$IMAGE" --arch v3 --library-name frccr_upgrader 2>&1 | grep -E 'Finished building|^Error|error\[' || true)
built=$(solana-verify get-executable-hash "$W/src/target/deploy/frccr.so")
live=$(solana-verify -u "$U" get-program-hash "$ID" 2>&1 | mask | tail -1)
ubuilt=$(solana-verify get-executable-hash "$W/src/programs/upgrader/target/deploy/frccr_upgrader.so")
ulive=$(solana-verify -u "$U" get-program-hash "$UPG" 2>&1 | mask | tail -1 || true)   # not deployed yet: an error, not a stop
echo "frccr     built $built"
echo "          live  $live"
echo "upgrader  built $ubuilt"
echo "          live  $( [ "${#ulive}" = 64 ] && echo "$ulive" || echo "not deployed" )"
mkdir -p target/verifiable && cp "$W/src/target/deploy/frccr.so" target/verifiable/frccr.so
cp "$W/src/programs/upgrader/target/deploy/frccr_upgrader.so" target/verifiable/frccr_upgrader.so
if [ "$built" = "$live" ]; then echo "devnet already runs the verifiable FR-CCR build"; exit 0; fi
if [ "${1:-}" = "--deploy" ]; then
  # FR-CCR cannot upgrade itself inside its own reveal (docs/UPGRADER.md), so the upgrade goes through the upgrader:
  # an approval in a reveal by frccr-self, then an execution. First make room if the new binary is larger.
  need=$(stat -c %s target/verifiable/frccr.so)
  have=$($B/solana program show "$ID" -u "$U" 2>&1 | mask | awk '/Data Length/ {print $3}')
  if [ -n "$have" ] && [ "$need" -gt "$have" ]; then
    more=$((need - have + 4096)); [ "$more" -ge 10240 ] || more=10240   # the loader refuses smaller extensions
    echo "extending the program by $more bytes ($have -> $((have + more)))"
    $B/solana program extend "$ID" "$more" -u "$U" 2>&1 | mask | tail -1
  fi
  LOG=target/verifiable/upgrade.log
  (cd client && PATH="$B:$PATH" FRCCR_RPC="$U" node cli.mjs upgrade "$ID" ../target/verifiable/frccr.so --upgrader "$UPG" --name frccr-self) 2>&1 | mask > "$LOG" || true
  tail -8 "$LOG"; echo "(full log: $LOG)"
  # if this upgrade grew the account layout, frccr-self must be grown before its next action (a no-op otherwise)
  (cd client && FRCCR_RPC="$U" node cli.mjs migrate --name frccr-self) 2>&1 | mask | grep -v '^warning' || true
  # solana-verify reads finalized data; give the upgrade time to finalize
  for k in $(seq 1 20); do live=$(solana-verify -u "$U" get-program-hash "$ID" 2>&1 | mask | tail -1); [ "$built" = "$live" ] && break; sleep 3; done
  [ "$built" = "$live" ] && echo "devnet now runs the verifiable build" || { echo "STILL DIFFERS"; exit 1; }
else
  echo "differs from devnet: run with --deploy to upgrade devnet to the verifiable binary"
fi
