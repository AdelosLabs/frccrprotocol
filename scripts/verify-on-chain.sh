#!/usr/bin/env bash
# Once the repository is public: rebuild from it at a given commit inside the official image, check the result matches
# the deployed program, and write the verification record (repository, commit, build arguments) on chain through
# OtterSec's verify program, signed by the upgrade authority.
#   bash scripts/verify-on-chain.sh https://github.com/<org>/<repo> <commit>
# On devnet the record is where it stops; the green "Verified" badge (remote job) is mainnet only: CLUSTER=mainnet.
set -euo pipefail
REPO=${1:?public repository URL}; COMMIT=${2:?commit}
CLUSTER=${CLUSTER:-devnet}
U="${FRCCR_RPC:?set FRCCR_RPC to an RPC URL for $CLUSTER}"
mask() { sed "s/$K/***/g"; }
ID=678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe
solana-verify -u "$U" verify-from-repo "$REPO" --program-id "$ID" --commit-hash "$COMMIT" --library-name frccr \
  --base-image solanafoundation/solana-verifiable-build:4.4.2 --arch v3 -y 2>&1 | mask | tail -6
[ "$CLUSTER" = mainnet ] && solana-verify -u "$U" remote submit-job --program-id "$ID" --uploader "$(solana address)" 2>&1 | mask | tail -3 || true
