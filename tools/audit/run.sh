#!/usr/bin/env bash
# The audit: every check this repository has, in one run, with a control for each scanner that could fail silently.
#   bash tools/audit/run.sh            all checks except mutation testing (minutes)
#   bash tools/audit/run.sh --mutants  also mutation testing of the engine (tens of minutes)
#
# A scanner that finds nothing has either found nothing or not run. So each one is also run on a control that must
# produce findings (a file that breaks every custom rule, a fake keypair), and the audit fails if the control is quiet.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd); cd "$ROOT"
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
FAIL=0
pass() { printf '  PASS  %s\n' "$1"; }
fail() { printf '  FAIL  %s\n' "$1"; FAIL=1; }
step() { printf '\n== %s\n' "$1"; }

step "clippy: the engine under its lint wall (no unsafe, unwrap, unchecked indexing or narrowing casts)"
if cargo clippy -q -p frccr-engine --all-targets -- -D warnings 2>"$TMP/clippy"; then pass "frccr-engine"; else fail "frccr-engine"; grep -E "^(error|warning)|-->" "$TMP/clippy" | head -20; fi


step "tests: core, wallet, engine (unit, vectors, differential against @solana/kit)"
for p in frccr-core frccr-wallet frccr-engine; do
  if cargo test -q -p "$p" >"$TMP/t" 2>&1; then pass "$p ($(grep -oE '[0-9]+ passed' "$TMP/t" | awk '{s+=$1} END {print s}') tests)"; else fail "$p"; grep -E "panicked|FAILED|error" "$TMP/t" | head -10; fi
done

step "Falcon verifier: frccr-fnvrfy against fn-dsa and FIPS 202, and the shared session vectors"
for t in "frccr-fnvrfy" "frccr-falcon"; do
  if cargo test -q -p "$t" >"$TMP/t" 2>&1; then pass "$t ($(grep -oE '[0-9]+ passed' "$TMP/t" | awk '{s+=$1} END {print s}') tests)"; else fail "$t"; grep -E "panicked|FAILED|error" "$TMP/t" | head -10; fi
done
for t in linearity decoder; do
  if cargo test -q --release -p frccr-fnvrfy --test "$t" -- --ignored >"$TMP/t" 2>&1; then pass "$t (exhaustive, release)"; else fail "$t"; grep -E "panicked|FAILED|error" "$TMP/t" | head -10; fi
done
if (cd client && node test/falcon-vectors.mjs >"$TMP/fv" 2>&1); then pass "WebAssembly wallet on vectors/falcon-v3.json"; else fail "falcon vectors (js)"; grep FAIL "$TMP/fv"; fi
if [ -x "$HOME/isabelle/Isabelle2026/bin/isabelle" ]; then
  if "$HOME/isabelle/Isabelle2026/bin/isabelle" build -o threads=2 -D proofs/isabelle/fnvrfy >"$TMP/isa" 2>&1 && ! grep -qE "sorry|oops|axiomatization" proofs/isabelle/fnvrfy/*.thy; then
    pass "Isabelle: butterfly congruences"; else fail "Isabelle: butterfly congruences"; tail -5 "$TMP/isa"; fi
  if "$HOME/isabelle/Isabelle2026/bin/isabelle" build -o threads=2 -D proofs/isabelle/events >"$TMP/isa" 2>&1 && ! grep -qE "sorry|oops|axiomatization" proofs/isabelle/events/*.thy; then
    pass "Isabelle: event inclusion (game step G6)"; else fail "Isabelle: event inclusion"; tail -5 "$TMP/isa"; fi
  if "$HOME/isabelle/Isabelle2026/bin/isabelle" build -o threads=2 -D proofs/isabelle/banded >"$TMP/isa" 2>&1 && ! grep -qE "sorry|oops|axiomatization" proofs/isabelle/banded/*.thy; then
    pass "Isabelle: banded tree binding (band, tail, broken twin)"; else fail "Isabelle: banded tree binding"; tail -5 "$TMP/isa"; fi
else printf '  SKIP  Isabelle not installed at ~/isabelle\n'; fi
# Tamarin: the symbolic ledger model must prove all five lemmas, and each weakened design must lose the one it breaks
TAM="${TAMARIN:-$HOME/tools/tamarin/tamarin-prover}"
if [ -x "$TAM" ]; then
  export PATH="$(dirname "$TAM")/maude:$PATH"
  tam() { (cd proofs && "$TAM" --prove ${1:+-D=$1} frccr.spthy 2>&1) | grep -E '^\s+\w+ \((all|exists)-traces?\): ' | sed -E 's/ \([0-9]+ steps\)//; s/\s+/ /g'; }
  b=$(tam ""); if [ "$(grep -c 'verified' <<<"$b")" = 5 ] && ! grep -q 'falsified\|incomplete' <<<"$b"; then pass "Tamarin: ledger model, 5 lemmas"; else fail "Tamarin: ledger model"; echo "$b"; fi
  for v in EARLY_REVEAL:no_forgery LATE_COMMIT:no_forgery UNFINAL:no_forgery REUSE:no_forgery UNBOUND_RID:no_forgery NO_DEDUP:at_most_once; do
    r=$(tam "${v%%:*}"); if grep -q " ${v##*:} (all-traces): falsified" <<<"$r"; then pass "Tamarin: ${v%%:*} is attacked (${v##*:})"; else fail "Tamarin: ${v%%:*} not attacked"; fi
  done
else printf '  SKIP  Tamarin (install to ~/tools/tamarin or set TAMARIN)\n'; fi
# EasyCrypt: every game hop and the composed protocol bound, offline in the pinned frccr-ec image (scripts/ec-setup.sh)
if docker image inspect frccr-ec >/dev/null 2>&1; then
  bash scripts/ec-check.sh >"$TMP/ec" 2>&1
  n_ok=$(grep -oE "OK [A-Za-z]+\.ec" "$TMP/ec" | wc -l); n_all=$(ls proofs/ec/*.ec | wc -l)
  if [ "$n_ok" = "$n_all" ] && ! grep -qwE "admit|admitted" proofs/ec/*.ec; then pass "EasyCrypt: $n_ok of $n_all files, nothing admitted"
  else fail "EasyCrypt: $n_ok of $n_all files"; grep -oE "FAIL [A-Za-z]+\.ec" "$TMP/ec"; fi
else printf '  SKIP  EasyCrypt (run scripts/ec-setup.sh once)\n'; fi
# the banded tree's structure proofs are quick, so every audit runs them
for h in banded_slot_is_exact banded_path_len_bounds shape_bit_never_shifts banded_verifier_refuses_every_other_length; do
  if (cd crates/frccr-kani && cargo kani -Z stubbing --harness "$h" >"$TMP/kani.log" 2>&1) && grep -q "VERIFICATION:- SUCCESSFUL" "$TMP/kani.log"; then pass "kani $h"; else fail "kani $h"; fi
done
if [ "${KANI:-0}" = 1 ]; then
  for h in fnvrfy_fwd2 fnvrfy_fwd4 fnvrfy_inv4 fnvrfy_inv2 fnvrfy_keccak_round fnvrfy_decode_never_panics; do
    if (cd crates/frccr-kani && cargo kani --harness "$h" >"$TMP/kani.log" 2>&1) && grep -q "VERIFICATION:- SUCCESSFUL" "$TMP/kani.log"; then pass "kani $h"; else fail "kani $h"; fi
  done
else printf '  SKIP  Kani harnesses (KANI=1 to run them, about 15 minutes)\n'; fi
# libFuzzer on the banded verifier (needs nightly and cargo-fuzz); FUZZ_SECONDS sets the budget
if [ "${FUZZ:-0}" = 1 ]; then
  if (cd crates/frccr-core && mkdir -p fuzz/corpus/banded && cargo +nightly fuzz run banded fuzz/corpus/banded -- \
        -max_total_time="${FUZZ_SECONDS:-300}" -max_len=4096 >"$TMP/fz" 2>&1); then
    pass "fuzz banded ($(grep -oE 'Done [0-9]+ runs' "$TMP/fz"))"; else fail "fuzz banded"; grep -E 'panicked|SUMMARY|artifact' "$TMP/fz" | head -5; fi
else printf '  SKIP  fuzzing (FUZZ=1 to run it)\n'; fi

step "semgrep: this repository's rules (provider URLs, secrets in strings, unwrap on untrusted data)"
R=tools/audit/semgrep-frccr.yml
semgrep --config "$R" --metrics=off --json crates programs/frccr/src >"$TMP/sg.json" 2>/dev/null
python3 - "$TMP/sg.json" <<'PY' && pass "no findings, no rule errors" || fail "custom rules"
import json, sys
d = json.load(open(sys.argv[1]))
for e in d["errors"]: print("   rule error:", e.get("message", "")[:150])
for r in d["results"]: print("   ", r["check_id"].split(".")[-1], r["path"], r["start"]["line"])
sys.exit(1 if d["errors"] or d["results"] else 0)
PY
(cd tools/audit/control && semgrep --config "$ROOT/$R" --metrics=off --json crates 2>/dev/null) >"$TMP/sgc.json"
n=$(python3 -c "import json; print(len(json.load(open('$TMP/sgc.json'))['results']))")
[ "$n" -ge 8 ] && pass "control: $n findings in the deliberately bad file (8 expected)" || fail "control: only $n findings, a rule has gone blind"

step "semgrep: public Rust rules"
semgrep --config p/rust --metrics=off --json crates programs/frccr/src >"$TMP/sgp.json" 2>/dev/null
python3 - "$TMP/sgp.json" <<'PY' && pass "no findings" || fail "public Rust rules"
import json, sys
d = json.load(open(sys.argv[1]))
if not d["paths"]["scanned"]: print("   nothing scanned (offline?)"); sys.exit(1)
for r in d["results"]: print("   ", r["check_id"].split(".")[-1], r["path"], r["start"]["line"])
sys.exit(1 if d["results"] else 0)
PY

step "dependencies: RustSec (cargo audit), OSV (osv-scanner), policy (cargo deny)"
if cargo audit -q --ignore RUSTSEC-2026-0620 --ignore RUSTSEC-2025-0141 >"$TMP/audit" 2>&1; then pass "cargo audit (2 accepted advisories, reasons in deny.toml)"; else fail "cargo audit"; grep -E "^(Crate|ID|Title)" "$TMP/audit" | head -12; fi
osv-scanner scan source -L Cargo.lock -L client/package-lock.json --format json >"$TMP/osv.json" 2>/dev/null
python3 - "$TMP/osv.json" <<'PY' && pass "osv-scanner (only accepted advisories, reasons in deny.toml)" || fail "osv-scanner"
import json, sys
# bincode, via Solana and Anchor (reason in deny.toml)
accepted = {"RUSTSEC-2025-0141",
           }
d = json.load(open(sys.argv[1])); bad = []
for r in d.get("results", []):
    for p in r.get("packages", []):
        for v in p.get("vulnerabilities", []):
            ids = {v["id"], *v.get("aliases", [])}
            if not ids & accepted: bad.append((p["package"]["name"], p["package"]["version"], v["id"]))
for b in bad: print("   ", *b)
sys.exit(1 if bad else 0)
PY
if cargo deny check >"$TMP/deny" 2>&1; then pass "cargo deny (advisories, bans, licences, sources)"; else fail "cargo deny"; grep -E "^error" "$TMP/deny" | head -10; fi

step "secrets: gitleaks over git history and over files git would pick up"
if gitleaks git --no-banner -c .gitleaks.toml . >"$TMP/gl" 2>&1; then pass "history"; else fail "history"; grep -E "RuleID|File|Commit" "$TMP/gl" | head -12; fi
mkdir -p "$TMP/u"; git ls-files -o --exclude-standard | while read -r f; do mkdir -p "$TMP/u/$(dirname "$f")"; cp "$f" "$TMP/u/$f"; done
if gitleaks dir --no-banner -c .gitleaks.toml "$TMP/u" >"$TMP/glu" 2>&1; then pass "untracked files not ignored"; else fail "untracked files"; grep -E "RuleID|File" "$TMP/glu" | head -8; fi
mkdir -p "$TMP/k"; python3 -c "import json,os; print(json.dumps(list(os.urandom(64))))" >"$TMP/k/id.json"
gitleaks dir --no-banner -c .gitleaks.toml "$TMP/k" >/dev/null 2>&1 && fail "control: a fake keypair went unnoticed" || pass "control: a fake keypair is caught"

if [ "${1:-}" = "--mutants" ]; then
  step "mutation testing: every change to the engine's pure layer must be caught by a test"
  cargo mutants -p frccr-engine -f crates/frccr-engine/src/sol.rs -f crates/frccr-engine/src/ix.rs -o "$TMP/mut" >"$TMP/m" 2>&1
  [ -f "$TMP/mut/mutants.out/outcomes.json" ] || { fail "cargo mutants did not run"; tail -5 "$TMP/m"; }
  missed=$(cat "$TMP/mut/mutants.out/missed.txt" 2>/dev/null | wc -l)
  [ "$missed" -eq 0 ] && pass "no surviving mutant ($(tail -1 "$TMP/m"))" || { fail "$missed mutants survive"; sed "s/^/  MISSED  /" "$TMP/mut/mutants.out/missed.txt"; }
fi

echo
[ "$FAIL" -eq 0 ] && echo "AUDIT PASS" || echo "AUDIT FAIL"
exit "$FAIL"
