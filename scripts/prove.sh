#!/usr/bin/env bash
# Machine-check the FR-CCR ledger rules with Tamarin. Needs Tamarin 1.12.0 and Maude 3.5.1.
# The base theory must verify every lemma. Each weakened design must have no_forgery falsified (NO_DEDUP: at_most_once),
# which shows the lemmas are not vacuous. Full outputs go to proofs/out/.
set -uo pipefail
cd "$(dirname "$0")/.."
T=~/.local/tamarin
if [ ! -x "$T/tamarin-prover" ]; then
  tar -xzf "$T/dl/tamarin-prover-1.12.0-linux64-ubuntu.tar.gz" -C "$T" && mkdir -p "$T/maude" &&
  unzip -oq "$T/dl/Maude-3.5.1-linux-x86_64.zip" -d "$T/maude" && chmod +x "$T/tamarin-prover" "$T/maude/maude"
fi
export PATH="$T:$T/maude:$PATH"
tamarin-prover --version | head -1
mkdir -p proofs/out
ok=1
run() { # name flag expectation [lemma that must be falsified, default no_forgery]
  local out=proofs/out/$1.txt
  if [ -n "$2" ]; then timeout 1800 tamarin-prover --prove proofs/frccr.spthy -D="$2" > "$out" 2>&1
  else timeout 1800 tamarin-prover --prove proofs/frccr.spthy > "$out" 2>&1; fi
  echo "== $1"; sed -n '/summary of summaries/,$p' "$out" | grep -E "^\s+[a-z_]+ \(" || { echo "  no summary, see $out"; tail -5 "$out"; ok=0; }
  if grep -qi "wellformedness check failed" "$out"; then echo "  WELLFORMEDNESS WARNING, see $out"; ok=0; fi
  if [ "$3" = verified ]; then
    grep -E "^\s+[a-z_]+ \(" "$out" | grep -vq "verified" && ok=0
  else
    grep -E "^\s+${4:-no_forgery} \(" "$out" | grep -q "falsified" || ok=0
  fi
}
run base "" verified
for v in EARLY_REVEAL UNFINAL REUSE LATE_COMMIT UNBOUND_RID BARE_VETO NO_SKIP NO_FINISH_SKIP; do run "$v" "$v" falsified; done
run NO_DEDUP NO_DEDUP falsified at_most_once
[ $ok = 1 ] && echo "RESULT: base verified, all nine weakened designs attacked" || echo "RESULT: something unexpected, see proofs/out/"
