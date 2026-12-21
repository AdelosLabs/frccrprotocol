#!/usr/bin/env bash
# Build the HALF browser demo into crates/half-wasm/web (static files: serve the folder as it is).
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --release --target wasm32-unknown-unknown -p half-wasm
cp "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/half_wasm.wasm" crates/half-wasm/web/half_wasm.wasm
echo "built: crates/half-wasm/web ($(wc -c < crates/half-wasm/web/half_wasm.wasm) bytes of wasm)"
