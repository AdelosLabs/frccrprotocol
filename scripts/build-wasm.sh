#!/usr/bin/env bash
# Build the Rust wallet core for WebAssembly and place it next to the JS client.
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --offline --release --target wasm32-unknown-unknown -p frccr-wasm
cp "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/frccr_wasm.wasm" client/frccr_wasm.wasm
ls -la client/frccr_wasm.wasm
