#!/usr/bin/env bash
# CLI rotation on a local validator: init, rotate (resuming with the same new keys), rotate again with the new keys,
# and the enroll command's refusal of a short recovery phrase. Needs a validator on 8999 (scripts/up.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
$B/solana-keygen new --no-bip39-passphrase --silent -o "$T/payer.json" >/dev/null
$B/solana airdrop 20 "$($B/solana-keygen pubkey "$T/payer.json")" -u http://127.0.0.1:8999 >/dev/null
C="node client/cli.mjs --cluster localnet --payer $T/payer.json --keys $T/keys --name t"
ok() { echo "PASS  $1"; }; bad() { echo "FAIL  $1"; exit 1; }
$C init >/dev/null
acct=$($C status | grep -o '"account": "[^"]*"')
$C rotate >/dev/null 2>&1 && bad "rotate without --yes must stop" || true
h1=$(sha256sum "$T/keys/t.main.key.next" | cut -c1-16)
$C rotate --yes >/dev/null 2>"$T/err" || { cat "$T/err"; bad "rotate"; }
h2=$(sha256sum "$T/keys/t.main.key" | cut -c1-16)
[ "$h1" = "$h2" ] && ok "rotate reuses the new keys it wrote before sending" || bad "new keys changed between runs"
[ "$($C status | grep -o '"account": "[^"]*"')" = "$acct" ] && ok "same account after rotation" || bad "account changed"
$C status | grep -q '"epoch": 1' && ok "epoch 1 after one rotation" || bad "epoch"
$C rotate --yes >/dev/null 2>"$T/err" || { cat "$T/err"; bad "second rotate"; }
$C status | grep -q '"epoch": 2' && ok "the new keys work: a second rotation, made with them, lands (epoch 2)" || bad "second rotation"
if $C enroll --wallet "$T/payer.json" --phrase-words 12 --yes 2>"$T/err"; then bad "12 words must be refused"; fi
grep -q "128 bits" "$T/err" && ok "enroll refuses a 12-word phrase without --accept-short-phrase" || { cat "$T/err"; bad "refusal message"; }
if $C enroll --wallet "$T/payer.json" --yes 2>"$T/err"; then bad "enroll without --phrase-words must stop"; fi
ok "enroll requires --phrase-words"
