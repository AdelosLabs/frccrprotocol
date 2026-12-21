#!/usr/bin/env bash
# One-time devnet setup of the upgrader (docs/UPGRADER.md). Run once: bash scripts/upgrader-devnet.sh
# Afterwards FR-CCR's own upgrades are `bash scripts/verified-build.sh --deploy`, and no ordinary key holds its
# authority at any point. Every step checks what is already done, so the script can be rerun after a stop.
# Cost: about 0.33 SOL of rent for the upgrader and about 0.002 SOL for the record, from your default wallet.
set -euo pipefail
cd "$(dirname "$0")/.."
B=~/.local/share/solana/install/releases/4.4.2/solana-release/bin
U="${FRCCR_RPC:?set FRCCR_RPC to a devnet RPC URL}"
mask() { sed "s/$K/***/g"; }
ID=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe          # FR-CCR
UPG=9vapdFp88d5S5CCRfXsuCZnDgrceMPsXY6LyevL2ZdCS         # the upgrader (keys/upgrader-keypair.json)
SELF=3kkgTFhgqZL9thybYvyVkLb5Wsm1UxPf9ZGZ1oNnfH5H        # the frccr-self FR-CCR account
[ "$($B/solana-keygen pubkey keys/upgrader-keypair.json)" = "$UPG" ] || { echo "keys/upgrader-keypair.json is not $UPG"; exit 1; }
cli() { (cd client && FRCCR_RPC="$U" node cli.mjs "$@" --name frccr-self) 2>&1 | mask | grep -vE '^warning|request id'; }
auth() { $B/solana program show "$1" -u "$U" 2>&1 | mask | grep -oP 'Authority: \K\w+' || true; }
hash() { solana-verify -u "$U" get-program-hash "$1" 2>&1 | mask | tail -1 || true; }

echo "== 1. verifiable builds of FR-CCR and the upgrader (several minutes)"
bash scripts/verified-build.sh
built=$(solana-verify get-executable-hash target/verifiable/frccr_upgrader.so)

echo; echo "== 2. the upgrader on devnet"
if [ "$(hash $UPG)" = "$built" ]; then echo "already deployed with this build"
elif [ "$(auth $UPG)" = "$SELF" ]; then
  echo "deployed, held by frccr-self, older build: upgrading it with one commit and reveal"
  cli upgrade $UPG ../target/verifiable/frccr_upgrader.so
else
  $B/solana program deploy target/verifiable/frccr_upgrader.so --program-id keys/upgrader-keypair.json -u "$U" 2>&1 | mask | tail -1
fi
for k in $(seq 1 20); do [ "$(hash $UPG)" = "$built" ] && break; sleep 3; done
[ "$(hash $UPG)" = "$built" ] && echo "devnet runs the verifiable upgrader ($built)" || { echo "upgrader hash differs from the build"; exit 1; }

echo; echo "== 3. frccr-self protects the upgrader"
if [ "$(auth $UPG)" = "$SELF" ]; then echo "already held by frccr-self"; else cli protect $UPG --yes; fi

echo; echo "== 4. FR-CCR goes under the upgrader"
# frccr-self was made under the devnet program from before the Falcon session fields (9 bytes shorter); the program
# now running cannot read it until it is grown. migrate is permissionless and does nothing to a current account.
cli migrate
a=$(auth $ID)
if [ "$a" = "$SELF" ]; then cli take $ID --upgrader $UPG --yes
else echo "FR-CCR's authority is $a (not frccr-self): already taken, or check before going on"; fi

echo; echo "== result"
echo "upgrader $UPG   authority $(auth $UPG)   (should be frccr-self $SELF)"
echo "FR-CCR   $ID   authority $(auth $ID)   (should be the upgrader record, not $SELF)"
