#!/usr/bin/env bash
# The upgrader republishing FR-CCR's IDL on a local validator, end to end through the CLI: an FR-CCR account protects
# the program, puts it under the upgrader (take), then `idl` stages a changed IDL, approves its hash in a reveal and
# has the record write it. Passes only if the upgrade authority is the record before and after and the program's
# bytes never change. program-metadata and FR-CCR's IDL account are copied from devnet (read only); nothing is deployed.
#   HELIUS_URL="<your devnet RPC URL>" bash scripts/upgrader-idl-test.sh
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
ID=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe; PM=ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S; META=FRRQQhmoRmSYCL3SNUPRPRGZSPk2XdZtMD7BKrqwzG6x
UPG=$($B/solana-keygen pubkey keys/upgrader-keypair.json)
: "${HELIUS_URL:?set HELIUS_URL (devnet RPC) to copy program-metadata and the IDL account}"
mask() { sed 's/api-key=[^&" ]*/api-key=***/g'; }
T=$(mktemp -d); trap 'kill $(cat .validator.pid) $(cat .watchdog.pid) 2>/dev/null; rm -rf "$T" test-ledger' EXIT
(cd programs/upgrader && $B/cargo-build-sbf --arch v3 2>&1 | grep -E "^error" || true)
$B/solana program dump $PM "$T/pm.so" -u "$HELIUS_URL" 2>&1 | mask | tail -1
$B/solana account $META --output json --output-file "$T/meta.json" -u "$HELIUS_URL" 2>&1 | mask | grep -i error || true
$B/solana-keygen new --no-bip39-passphrase --silent -o "$T/payer.json" >/dev/null
PAY=$($B/solana-keygen pubkey "$T/payer.json"); U=http://127.0.0.1:8999
PROGRAM_SO=programs/frccr-fast/target/deploy/frccr_fast.so AUTHORITY=$PAY WATCH_MB=${WATCH_MB:-1400} LOGDIR=${LOGDIR:-/tmp} \
  EXTRA_ARGS="--bpf-program $UPG programs/upgrader/target/deploy/frccr_upgrader.so --bpf-program $PM $T/pm.so --account $META $T/meta.json" \
  bash scripts/up.sh >/dev/null
for k in $(seq 1 60); do $B/solana cluster-version -u $U >/dev/null 2>&1 && break; sleep 1; done
$B/solana airdrop 50 "$PAY" -u $U >/dev/null
C="node client/cli.mjs --cluster localnet --payer $T/payer.json --keys $T/keys --name t"
$C init >/dev/null
$C protect $ID --yes >/dev/null
$C take $ID --upgrader "$UPG" --yes 2>&1 | grep -E "created|Authority" || true
auth() { $B/solana program show $ID -u $U | grep -oP 'Authority: \K\w+'; }
slot() { $B/solana program show $ID -u $U | grep -oP 'Last Deployed In Slot: \K\d+'; }
a0=$(auth); s0=$(slot); echo "authority before: $a0"
python3 -c "import json,sys; d=json.load(open('idl/frccr.json')); d.setdefault('metadata',{})['description']='republished by the upgrader record'; json.dump(d,open(sys.argv[1],'w'),indent=2)" "$T/idl.json"
$C idl $ID "$T/idl.json" --upgrader "$UPG" 2>&1 | grep -vE "^warning|request id"
a1=$(auth); s1=$(slot); echo "authority after:  $a1"
[ "$a0" = "$a1" ] && [ "$a0" != "$PAY" ] && echo "PASS the upgrade authority stayed with the record" || { echo "FAIL authority $a0 -> $a1"; exit 1; }
[ "$s0" = "$s1" ] && echo "PASS the program was not redeployed (last deployed slot $s1)" || { echo "FAIL deployed slot $s0 -> $s1"; exit 1; }
