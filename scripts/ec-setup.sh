#!/usr/bin/env bash
# One-time: pull EasyCrypt's official test image (EasyCrypt + Why3 + Z3/Alt-Ergo/CVC5 preinstalled) and tag it
# frccr-ec so scripts/ec-check.sh never pulls anything.
set -euo pipefail
for t in r2026.10 latest; do
  if docker pull "ghcr.io/easycrypt/ec-test-box:$t"; then
    docker tag "ghcr.io/easycrypt/ec-test-box:$t" frccr-ec
    docker run --rm frccr-ec sh -lc 'opam exec -- easycrypt config 2>&1 | head -20'
    echo "ready: frccr-ec = ec-test-box:$t"; docker image ls frccr-ec; exit 0
  fi
done
echo "could not pull ec-test-box"; exit 1
