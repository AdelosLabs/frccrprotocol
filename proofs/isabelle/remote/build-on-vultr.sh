#!/usr/bin/env bash
# Build the FR-CCR quantum (QROM) Isabelle session on a throwaway cloud machine.
#   start:   bash build-on-vultr.sh IP start     uploads the theories, installs Isabelle + AFP, starts the build
#   watch:   bash build-on-vultr.sh IP status    last log lines, memory, whether it is still running
#   fetch:   bash build-on-vultr.sh IP fetch     copies the build log (and session log) back here
# The machine holds only Isabelle, the AFP and the two theory files: no keys, no wallet material.
# Destroy the machine in the Vultr console once fetch has run.
set -euo pipefail
PROOF_SSH_KEY=${PROOF_SSH_KEY:?set PROOF_SSH_KEY to the SSH key for the proof server}
IP=${1:?usage: build-on-vultr.sh IP start|status|fetch}; CMD=${2:-status}
HERE=$(cd "$(dirname "$0")" && pwd); THY=$(cd "$HERE/.." && pwd)
SSH=(ssh -i "$PROOF_SSH_KEY" -o BatchMode=yes -o StrictHostKeyChecking=accept-new -o ConnectTimeout=15 "root@$IP")
SCP=(scp -i "$PROOF_SSH_KEY" -o BatchMode=yes -o StrictHostKeyChecking=accept-new)
ISA_URL=https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026_linux.tar.gz
AFP_URL=https://www.isa-afp.org/release/afp-2026-12-07.tar.gz

case "$CMD" in
start)
  "${SSH[@]}" 'mkdir -p /root/build/frccr'
  "${SSH[@]}" 'mkdir -p /root/build/frccr/next'
  "${SCP[@]}" "$THY/ROOT" "$THY"/*.thy "root@$IP:/root/build/frccr/"
  if ls "$THY"/next/*.thy >/dev/null 2>&1; then "${SCP[@]}" "$THY"/next/*.thy "root@$IP:/root/build/frccr/next/"; fi
  "${SCP[@]}" "$HERE/afp-thin-ROOTS" "root@$IP:/root/build/afp-thin-ROOTS"
  "${SSH[@]}" bash -s "$ISA_URL" "$AFP_URL" "${SESSION:-FRCCR_QROM}" <<'REMOTE'
set -euo pipefail
ISA_URL=$1; AFP_URL=$2; S=$3; cd /root/build
export DEBIAN_FRONTEND=noninteractive
command -v curl >/dev/null || { apt-get update -qq && apt-get install -y -qq curl ca-certificates tar fontconfig >/dev/null; }
[ -d Isabelle2026 ] || curl -fsSL "$ISA_URL" | tar xz
[ -d afp-2026-12-07 ] || curl -fsSL "$AFP_URL" | tar xz
mkdir -p afp-thin && cp afp-thin-ROOTS afp-thin/ROOTS
while read -r e; do [ -n "$e" ] && ln -sfn "/root/build/afp-2026-12-07/thys/$e" "afp-thin/$e"; done < afp-thin-ROOTS
mkdir -p /root/.isabelle/Isabelle2026/etc
echo 'ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms512m -Xmx6g -Xss16m"' > /root/.isabelle/Isabelle2026/etc/settings
T=$(( $(nproc) > 1 ? $(nproc) : 1 ))
nohup bash -c "Isabelle2026/bin/isabelle build -b -v -j 1 -o threads=$T -d afp-thin -d frccr $S > build.log 2>&1; echo \"exit \$?\" >> build.log" >/dev/null 2>&1 &
echo "build started with $T threads"
REMOTE
  ;;
status)
  "${SSH[@]}" 'tail -4 /root/build/build.log; echo; free -m | sed -n 2p; pgrep -f "[i]sabelle build" >/dev/null && echo RUNNING || echo FINISHED'
  ;;
fetch)
  STAMP=$(date +%Y-%m-%d-%H%M)
  "${SCP[@]}" "root@$IP:/root/build/build.log" "$HERE/vultr-build-$STAMP.log"
  "${SSH[@]}" 'ls /root/.isabelle/Isabelle2026/heaps/*/log/FRCCR_QROM* 2>/dev/null' | while read -r f; do
    "${SCP[@]}" "root@$IP:$f" "$HERE/" || true; done
  echo "fetched into $HERE; destroy the machine in the Vultr console now"
  ;;
*) echo "unknown command $CMD"; exit 2 ;;
esac
