#!/usr/bin/env bash
# Check the EasyCrypt proofs in proofs/ec with the local frccr-ec image (made once by scripts/ec-setup.sh).
# No network, proofs mounted read-only. Usage: scripts/ec-check.sh [file.ec ...]  (default: every .ec file)
set -uo pipefail
cd "$(dirname "$0")/../proofs/ec"
docker image inspect frccr-ec >/dev/null 2>&1 || { echo "run scripts/ec-setup.sh first"; exit 2; }
if [ "${1:-}" = "--goals" ]; then
  # Batch mode that prints the goal open at the first error (same image, no network, read-only).
  f=$(basename "$2")
  docker run --rm --network none -v "$PWD":/work:ro -w /work frccr-ec \
    sh -lc "opam exec -- easycrypt llm -lastgoals -timeout 20 -I /work $f" 2>&1 | tail -${3:-60}
  exit 0
fi
files=("$@"); [ ${#files[@]} -eq 0 ] && files=(*.ec)
rc=0
for f in "${files[@]}"; do
  f=$(basename "$f")
  echo "== $f"
  docker run --rm --network none -v "$PWD":/work:ro -w /work frccr-ec \
    sh -lc "opam exec -- easycrypt compile -no-eco -timeout 20 -I /work $f" 2>&1 | tail -40
  [ "${PIPESTATUS[0]}" = 0 ] && echo "OK $f" || { echo "FAIL $f"; rc=1; }
done
exit $rc
