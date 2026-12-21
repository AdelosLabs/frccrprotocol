#!/usr/bin/env bash
# The CLI, not just the programs, survives a stranger's lamports: `frccr enroll` must still enroll a wallet whose entry
# address was prefunded, and `frccr take` must still create the upgrader record (and only then move the authority) when
# the record address was prefunded. Local validator; the demo program is loaded at genesis, nothing is deployed.
#   bash scripts/cli-prefund-test.sh
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
ENR=7NhXhuVfq7ooSXV5MEauByyuex32NLQesgNixv6gV9TV
UPG=$($B/solana-keygen pubkey keys/upgrader-keypair.json)
U=http://127.0.0.1:8999
T=$(mktemp -d); trap 'bash scripts/down.sh >/dev/null 2>&1 || true; rm -rf "${T:?}"' EXIT
for k in payer wallet demo; do $B/solana-keygen new --no-bip39-passphrase --silent -o "$T/$k.json" >/dev/null; done
PAY=$($B/solana-keygen pubkey "$T/payer.json"); DEMO=$($B/solana-keygen pubkey "$T/demo.json")
EXTRA_ARGS="--bpf-program $ENR target/deploy/frccr_enroll.so --bpf-program $UPG programs/upgrader/target/deploy/frccr_upgrader.so --upgradeable-program $DEMO target/deploy/frccr_enroll.so $PAY" \
  WATCH_MB=${WATCH_MB:-1000} LOGDIR=${LOGDIR:-/tmp} bash scripts/up.sh >/dev/null
$B/solana airdrop 50 "$PAY" -u $U >/dev/null
RENT0=$($B/solana rent 0 -u $U --lamports | awk '/Rent-exempt minimum/ {print $3}')
set +e # from here each step is checked and counted, not fatal
pass=0; fail=0
ok() { if [ "$1" = 0 ]; then echo "PASS $2"; pass=$((pass+1)); else echo "FAIL $2"; fail=$((fail+1)); fi; }
tip() { $B/solana transfer "$1" "$(python3 -c "print($RENT0/1e9)")" --allow-unfunded-recipient -u $U --keypair "$T/payer.json" >/dev/null; }
C="node client/cli.mjs --cluster localnet --payer $T/payer.json --keys $T/keys"

# enroll: a stranger prefunds the wallet's entry address first
ENTRY=$(cd client && node -e "import('./enroll.mjs').then(async (m) => console.log(await m.entryAddress('$($B/solana-keygen pubkey "$T/wallet.json")')))")
tip "$ENTRY"
ok $? "a stranger sends $RENT0 lamports to the wallet's entry address $ENTRY"
out=$($C enroll --wallet "$T/wallet.json" --phrase-words none --yes 2>&1) && echo "$out" | grep -q '^enrolled'; ok $? "frccr enroll still enrolls the wallet"
out=$($C enroll --wallet "$T/wallet.json" --phrase-words none --yes 2>&1) || true
echo "$out" | grep -q 'already enrolled to [1-9A-HJ-NP-Za-km-z]\{32,44\} (slot [0-9]*)'; ok $? "a second frccr enroll reports the real entry: $(echo "$out" | tail -1 | cut -c1-90)"

# take: a stranger prefunds the upgrader record address first
$C init --name t >/dev/null
$C protect "$DEMO" --name t --yes >/dev/null
VAULT=$($C status --name t 2>/dev/null | python3 -c "import sys,json;print(json.load(sys.stdin)['account'])")
REC=$(cd client && node -e "
import('@solana/kit').then(async ({ getProgramDerivedAddress, getAddressEncoder, address }) => { const ae = getAddressEncoder();
  const [p] = await getProgramDerivedAddress({ programAddress: address('$UPG'), seeds: [Buffer.from('upgrader'), ae.encode(address('$DEMO')), ae.encode(address('$VAULT'))] });
  console.log(p); })")
tip "$REC"
ok $? "a stranger sends $RENT0 lamports to the record address $REC"
$C take "$DEMO" --upgrader "$UPG" --name t --yes >/dev/null 2>&1; ok $? "frccr take completes"
OWNER=$($B/solana account "$REC" -u $U --output json | python3 -c "import sys,json;a=json.load(sys.stdin)['account'];print(a['owner'], len(__import__('base64').b64decode(a['data'][0])))")
[ "$OWNER" = "$UPG 170" ]; ok $? "the record exists, owned by the upgrader, 170 bytes ($OWNER)"
AUTH=$($B/solana program show "$DEMO" -u $U | awk '/Authority/ {print $2}')
[ "$AUTH" = "$REC" ]; ok $? "the program's upgrade authority is the record"

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
