#!/usr/bin/env bash
# Run every Kani harness of crates/frccr-kani on a throwaway cloud machine (the wallet needs more memory than a laptop).
#   start:  bash kani-on-vultr.sh IP start    uploads the three crates, installs Kani if missing, runs each harness
#   watch:  bash kani-on-vultr.sh IP status   which harness is running, results so far, memory
#   fetch:  bash kani-on-vultr.sh IP fetch    copies the logs to proofs/evidence/raw/
#   It also runs the A7 constant-time taint check (examples/ct_valgrind.rs) under Valgrind before the harnesses.
# The machine gets the source of frccr-core, frccr-wallet, frccr-fnvrfy and frccr-kani only: no keys, no wallet material.
set -euo pipefail
PROOF_SSH_KEY=${PROOF_SSH_KEY:?set PROOF_SSH_KEY to the SSH key for the proof server}
IP=${1:?usage: kani-on-vultr.sh IP start|status|fetch}; CMD=${2:-status}
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
SSH=(ssh -i "$PROOF_SSH_KEY" -o BatchMode=yes -o StrictHostKeyChecking=accept-new -o ConnectTimeout=15 "root@$IP")
SCP=(scp -i "$PROOF_SSH_KEY" -o BatchMode=yes -o StrictHostKeyChecking=accept-new)
# the action round trips first (A4 part 1, new 13 Dec), then the cheap wallet harnesses; the vault roundtrip last,
# since it ran out of 16 GB before
HARNESSES="action_roundtrip_noop action_roundtrip_session_revoke action_roundtrip_tip action_roundtrip_transfer action_roundtrip_session_grant action_roundtrip_session_grant_falcon action_roundtrip_rotate action_roundtrip_solo action_roundtrip_batch2 action_roundtrip_invoke decode_short_refuses decode_never_panics project_frozen_stays project_reveal_window project_death_rules project_idempotent project_any_vault_no_panic encode_decode_roundtrip"

case "$CMD" in
start)
  STAGE=$(mktemp -d)
  mkdir -p "$STAGE/crates"
  for c in frccr-core frccr-wallet frccr-kani frccr-fnvrfy; do
    (cd "$ROOT/crates" && tar --exclude=target -cf - "$c") | (cd "$STAGE/crates" && tar -xf -)
  done
  # outside the main workspace the inherited dependency needs its version written out
  sed -i 's/solana-keccak-hasher = { workspace = true }/solana-keccak-hasher = "=3.1.0"/; s/solana-keccak-hasher = { workspace = true, features = \["sha3"\] }/solana-keccak-hasher = { version = "=3.1.0", features = ["sha3"] }/' "$STAGE/crates/frccr-core/Cargo.toml"
  grep -q "workspace = true" "$STAGE"/crates/*/Cargo.toml && { echo "a crate still inherits from the workspace"; exit 1; }
  (cd "$STAGE" && git -C "$ROOT" rev-parse --short HEAD > COMMIT && tar -czf kani-src.tgz crates COMMIT)
  "${SSH[@]}" 'rm -rf /root/kani && mkdir -p /root/kani'
  "${SCP[@]}" "$STAGE/kani-src.tgz" "root@$IP:/root/kani/"
  rm -rf "$STAGE"
  "${SSH[@]}" bash -s "$HARNESSES" <<'REMOTE'
set -euo pipefail
H="$*"; cd /root/kani && tar -xzf kani-src.tgz
[ -x "$HOME/.cargo/bin/cargo" ] || curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
. "$HOME/.cargo/env"
cargo kani --version >/dev/null 2>&1 || { cargo install --locked kani-verifier && cargo kani setup; }
cat > run.sh <<RUN
#!/usr/bin/env bash
. "\$HOME/.cargo/env"; cd /root/kani/crates/frccr-kani
{ echo "commit \$(cat /root/kani/COMMIT)"; cargo kani --version; nproc; free -g | head -2; } > /root/kani/machine.txt 2>&1
# A7: the constant-time taint check under Valgrind first (minutes), with its control that must be flagged
( echo "== ct_valgrind \$(date -u +%H:%M:%S)"
  for k in 1 2 3 4 5 6; do command -v valgrind >/dev/null && break; DEBIAN_FRONTEND=noninteractive apt-get install -y -qq valgrind >/dev/null 2>&1 || sleep 20; done
  cd /root/kani/crates/frccr-core && cargo build --release --example ct_valgrind -q 2>/root/kani/ct_build.log
  B=target/release/examples/ct_valgrind
  valgrind --error-exitcode=1 \$B clean > /root/kani/ct_clean.log 2>&1; echo "   clean exit \$? (want 0) \$(grep 'ERROR SUMMARY' /root/kani/ct_clean.log)"
  valgrind --error-exitcode=1 \$B control > /root/kani/ct_control.log 2>&1; echo "   control exit \$? (want 1) \$(grep 'ERROR SUMMARY' /root/kani/ct_control.log)"
) >> /root/kani/progress.txt
for h in $H; do
  echo "== \$h \$(date -u +%H:%M:%S)" >> /root/kani/progress.txt
  /usr/bin/time -v timeout \${KANI_TIMEOUT:-1200} cargo kani --harness proofs::\$h --exact > /root/kani/\$h.log 2>&1
  echo "   exit \$? \$(grep -E 'VERIFICATION:-|Complete -' /root/kani/\$h.log | tail -1) \$(grep 'Maximum resident' /root/kani/\$h.log)" >> /root/kani/progress.txt
done
echo "== done \$(date -u +%H:%M:%S)" >> /root/kani/progress.txt
RUN
chmod +x run.sh && rm -f progress.txt && nohup ./run.sh > run.out 2>&1 &
echo started
REMOTE
  ;;
status)
  "${SSH[@]}" 'cat /root/kani/progress.txt 2>/dev/null; free -g | sed -n 2p; uptime'
  ;;
fetch)
  D="$ROOT/proofs/evidence/raw/kani-$(date -u +%Y%m%d)"
  mkdir -p "$D"
  "${SCP[@]}" "root@$IP:/root/kani/*.log" "root@$IP:/root/kani/progress.txt" "root@$IP:/root/kani/machine.txt" "$D/"
  echo "logs in $D"
  ;;
*) echo "unknown command $CMD"; exit 1 ;;
esac
