#!/usr/bin/env bash
# FR-CCR upgrading itself through the upgrader, on a local validator: the FR-CCR program at its real address is protected
# by an FR-CCR account (starting on the Pinocchio build), put under the upgrader (take), upgraded to the verifiable build by an approval inside a reveal
# plus an execution, and handed back out (give, a reveal on the upgraded program). Checks of the upgrader alone:
# client/test/upgrader.mjs. Needs target/verifiable/frccr.so (scripts/verified-build.sh) and the upgrader built.
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
ID=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe
UPG=$($B/solana-keygen pubkey keys/upgrader-keypair.json)
T=$(mktemp -d); trap 'kill $(cat .validator.pid) $(cat .watchdog.pid) 2>/dev/null; rm -rf "$T" test-ledger' EXIT
$B/solana-keygen new --no-bip39-passphrase --silent -o "$T/payer.json" >/dev/null
PAY=$($B/solana-keygen pubkey "$T/payer.json"); U=http://127.0.0.1:8999
PROGRAM_SO=programs/frccr-fast/target/deploy/frccr_fast.so AUTHORITY=$PAY EXTRA_ARGS="--bpf-program $UPG programs/upgrader/target/deploy/frccr_upgrader.so" WATCH_MB=${WATCH_MB:-1400} \
  LOGDIR=${LOGDIR:-/tmp} bash scripts/up.sh >/dev/null
$B/solana airdrop 50 "$PAY" -u $U >/dev/null
# the validator starts FR-CCR on the Pinocchio build (same address, layout and encoding, different bytes), so the
# upgrade to the Anchor verifiable build is visible in the hash; it is smaller, so make room first, as on devnet
have=$($B/solana program show $ID -u $U | awk '/Data Length/ {print $3}'); need=$(stat -c %s target/verifiable/frccr.so)
[ "$need" -gt "$have" ] && $B/solana program extend $ID $((need - have)) -u $U --keypair "$T/payer.json" >/dev/null
C="node client/cli.mjs --cluster localnet --payer $T/payer.json --keys $T/keys --name t"
$C init >/dev/null
$C protect $ID --yes >/dev/null
before=$(solana-verify -u $U get-program-hash $ID | tail -1); echo "before: $before (Pinocchio build)"
$C take $ID --upgrader "$UPG" --yes 2>&1 | grep -E "created|Authority"
$C upgrade $ID target/verifiable/frccr.so --upgrader "$UPG" 2>&1 | grep -vE "^warning|request id"
built=$(solana-verify get-executable-hash target/verifiable/frccr.so | tail -1)
# solana-verify reads finalized data, about 32 slots behind; give the upgrade time to finalize
for k in $(seq 1 30); do after=$(solana-verify -u $U get-program-hash $ID | tail -1); [ "$after" = "$built" ] && break; sleep 2; done
echo "after:  $after"; [ "$after" = "$built" ] && [ "$before" != "$built" ] && echo "PASS FR-CCR upgraded itself to the verifiable build" || { echo "FAIL hash $after, built $built"; exit 1; }
$C give $ID --upgrader "$UPG" --to "$PAY" --yes 2>&1 | grep Authority
[ "$($B/solana program show $ID -u $U | grep -oP 'Authority: \K\w+')" = "$PAY" ] && echo "PASS a reveal on the upgraded program handed the authority back" || { echo FAIL give; exit 1; }
