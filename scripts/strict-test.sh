#!/usr/bin/env bash
# Quantum-strict and stake-weighted witnesses on a local validator (docs/QUANTUM-STRICT.md). Plants an Afterglow
# checkpoint at slot 10^9 and an epoch-stakes table for epoch 999, then runs both tests and stops the validator.
set -uo pipefail
cd "$(dirname "$0")/.."
D=$(mktemp -d)
python3 - "$D" <<'PY'
import base64, json, struct, sys
d = sys.argv[1]
latest = bytearray(175)
latest[0:8] = bytes([0xee, 0x54, 0x39, 0x5b, 0xde, 0x0a, 0xe5, 0xa7])
struct.pack_into('<Q', latest, 8, 10**9); latest[80] = 255
latest[81:103] = b'afterglow-attestation\x02'; struct.pack_into('<Q', latest, 135, 10**9)
table = bytearray(24 + 40)
struct.pack_into('<QQH', table, 0, 999, 100, 1); struct.pack_into('<Q', table, 24, 100); table[32:64] = bytes([5]) * 32
for name, key, owner, data in [('latest', '4CMuo1Av846ucgabiWVtL7Kyub6SGjhfXNz1RoZyfXMk', 'Afterg1owgMvi2UpoXsuQUsFYPEXR7MXJQfv3T5B1xGQ', latest),
                               ('stakes', '9rWmn3hLqDRk1o336UPsqCi7hsBys2mAdRcDtMPWDQVa', 'Stakes3chUwJJn6hX3Ts5oBP9nJCjd6HRRLyFa1mzYH', table)]:
    json.dump({'pubkey': key, 'account': {'lamports': 10**7, 'data': [base64.b64encode(bytes(data)).decode(), 'base64'],
               'owner': owner, 'executable': False, 'rentEpoch': 0, 'space': len(data)}}, open(f'{d}/{name}.json', 'w'))
PY
EXTRA_ARGS="--account 4CMuo1Av846ucgabiWVtL7Kyub6SGjhfXNz1RoZyfXMk $D/latest.json --account 9rWmn3hLqDRk1o336UPsqCi7hsBys2mAdRcDtMPWDQVa $D/stakes.json" \
  bash scripts/up.sh || exit 1
rc=0
[ -n "${ONLY_CHAIN:-}" ] || (cd client && RPC=http://127.0.0.1:8999 node test/quantum-strict.mjs) || rc=1
(cd client && RPC=http://127.0.0.1:8999 node test/quantum-strict-chain.mjs) || rc=1
bash scripts/down.sh; rm -rf "$D"
exit $rc
