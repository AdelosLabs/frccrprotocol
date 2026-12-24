# Post-quantum authorization on Solana: what it costs

FR-CCR rows are our measurements (hash suite v2, Keccak-256): the Anchor program on Solana devnet, 10 December 2026; the Pinocchio build on a local Agave 4.4.2 validator, 13 December 2026, where the Anchor program measures 34,394 CU on the same script. Other rows are as published by their authors (sources below). Vector rows: github.com/blueshift-gg/vector, read 13 December 2026, one signer's Verify and Advance measured in Mollusk by Blueshift.

| Approach | Rests on | On-chain cost per action | Transactions per action | Reusable key | Wallet state | Status |
|---|---|---|---|---|---|---|
| **FR-CCR** commit + reveal (transfer) | Hash (Keccak-256) | 10,063 + 24,880 = **34,943 CU** | 2 | Yes | **None** | Devnet |
| **FR-CCR, Pinocchio build** (`programs/frccr-fast`) | Hash (Keccak-256) | 1,841 + 12,402 = **14,243 CU** | 2 | Yes | **None** | Localnet, same tests as devnet |
| **FR-CCR, Pinocchio, banded tree** (shape 1, attempt 0) | Hash (Keccak-256) | 2,196 + 5,918 = **8,114 CU**, against 2,196 + 12,453 for the flat tree in the same harness | 2 | Yes | **None** | Localnet, 20 Dec 2026 |
| FR-CCR, Pinocchio, pipelined (steady state) | Hash (Keccak-256) | **14,243 CU** in one transaction: this reveal plus the next request's commit | **1** | Yes | **None** | Localnet |
| FR-CCR, Pinocchio, batch of 8 transfers | Hash | 1,841 + 16,194 = 18,035 CU, **2,254 CU per transfer** | 2 for all 8 | Yes | None | Localnet |
| FR-CCR `solo` transfer (reveal must be the only instruction besides compute budget) | Hash | Anchor 10,216 + 25,131 = 35,347 CU; Pinocchio 1,895 + 12,738 = 14,633 CU. Against a plain transfer in the same run (24,250 and 12,419 for the reveal) solo costs **881 CU** (Anchor) or **319 CU** (Pinocchio) and 34 bytes, for reading the instructions sysvar | 2 | Yes | None | Localnet, 13 Dec, TXV=1, after E1 |
| FR-CCR batch of up to 8 actions (Anchor) | Hash | One commit + one reveal for all; 8 transfers 10,165 + 34,354, 5,565 CU each | 2 | Yes | None | Devnet |
| FR-CCR session transfer (fast path, capped) | ed25519 within a cap set by the hash key | One instruction | 1 | Yes | None | Devnet |
| FR-CCR Falcon-512 session transfer (`crates/frccr-fnvrfy`, prepared key, FIPS 206 FN-DSA) | Lattices within a cap set by the hash key | **210,600 to 212,200 CU** for the whole transaction; fn-dsa-vrfy 0.4.0 in the same test: 613,735 | 1 | Yes | None | Localnet, 14 Dec |
| Falcon-512 verified in a program (Blueshift) | Lattices | 174,931 CU (SHAKE256), 132,742 (TurboSHAKE256): prepared key, Falcon round-3 signing (no hpk, no mu), verifier in Mollusk | 1 | Yes | None | Program |
| Quorum Falcon approval | Lattices | ~350,000 CU | 1+ | Yes | None | Devnet |
| Quorum Winternitz approval | Hash | ~1,400,000 CU | 1+ | One-time keys | Yes | Devnet |
| SLH-DSA (Yano, ePrint 2025/1741) | Hash | ~501,000 CU, signature uploaded in chunks | Several | Yes | None | Devnet study |
| Winternitz vault (Blueshift) | Hash | n/a | 1 | No (one-shot vaults) | Moves funds each spend | Mainnet |
| Vector + Winternitz verifier (Blueshift, Dec 2026) | Hash (Keccak-256) | ~36,200 CU | 1 | One-time keys, each names the next | **Yes**: record a key as used before signing, one transaction in flight | Unaudited, not deployed |
| Vector + XMSS verifier (Blueshift, Dec 2026) | Hash (Keccak-256) | ~37,800 CU | 1 | 256 signatures per key | **Yes**: persist the leaf counter before signing | Unaudited, not deployed |
| Vector + ML-DSA-44 verifier (Blueshift, Dec 2026) | Lattices | ~260,000 CU | 1 | Yes | Nonce only | In audit |

## Falcon session transfers

`crates/frccr-fnvrfy` verifies FN-DSA-512 (FIPS 206, the scheme the wallet signs with through fn-dsa 0.4.0) and gives
fn-dsa-vrfy's answer for every input (`tests/differential.rs`). A session payment carries the key in prepared form:
h decoded and scaled by 1/512, plus hpk = SHAKE256(pk), 1,088 bytes, named in the grant by its suite hash. The signed
message is the 48-byte suite digest of the payment's fields, so mu takes one Keccak permutation. Measured per step on a local
Agave 4.4.2 validator (14 December 2026, `cu-trace` build; the Anchor program measures the same within 200 CU):

| Step | fn-dsa-vrfy 0.4.0 | frccr-fnvrfy |
|---|---|---|
| public key: SHAKE256(pk) and decode | 106,625 | none (prepared; a hash check of about 1,300) |
| signature decode | 39,451 | 28,810 |
| mu | 34,539 | 10,294 |
| hash to point (8 or 9 Keccak permutations) | 159,733 | 84,520 |
| forward NTT | 125,885 | 36,459 |
| product and inverse NTT | 125,591 | 41,500 |
| norms | 24,791 | 7,902 |
| whole transaction | 613,735 | 210,600 to 212,200 |

Against Blueshift's 174,931: their figure is the verifier alone in Mollusk, for Falcon round-3 signatures that hash
neither the public key nor a mu. Our steps that match theirs (decode through norms, no mu) come to about 199,000. The
difference is mostly Keccak: a round is 384 instructions here (lane complementing leaves 6 NOTs a round; the VM has no
rotate and no and-not, so each of the 29 rotations costs four instructions). The payment
travels in a version 1 transaction of 2,034 bytes.

## The Pinocchio build

`programs/frccr-fast` is the same program without the framework: same program id, instruction encoding, account
layout, checks and error codes, so the same client and the same 37 end-to-end checks run against either build. It
reads and writes the vault in place, hashes with no heap (`frccr_core::flat`, which a test holds to the exact bytes
of the reference functions), and drops the per-reveal log line (the `Authorized` event is emitted byte for byte as
before). It skips re-deriving the vault's address on each call: only `register` can create an account with the
Vault discriminator owned by this program, and it creates it at the label's address.

Where a reveal's 12,402 CU go (a profiling build, `--features cu-trace`, each probe's own cost removed):

| Step | CU |
|---|---|
| Merkle path, 16 levels plus the leaf (17 hashes) | ~8,000 |
| Commitment | ~930 |
| Receipt hash, request log and grant checks | ~1,000 |
| Head; params hash and context | ~520; ~490 |
| Finality guard (clock, vote-account roots) | ~300 |
| Everything else: entry, parsing, vault checks, action decoding, event, effects, payout | ~1,400 |

So the reveal is now the price of the hash suite: 21 hashes of 384 bits, two Keccak syscalls each. Going lower means
changing the suite (shorter outputs, which needs the tightness result in `docs/TIGHTNESS.md`, or a wider tree,
which trades compute for reveal bytes), not the code.

**How to read the comparison with Vector.** Our figure is a whole action on a validator: both transactions, the
transfer, the finality guard and the request log. Vector's are one signer's Verify and Advance in Mollusk, without
the action it authorizes. Even so, an FR-CCR action costs about 40% of a Vector Winternitz or XMSS verification, and
the wallet keeps no state. A single action on its own takes two transactions, two base fees (10,000 lamports)
where Vector pays one. A wallet with more than one request removes that: it puts the next request's commit in the
same transaction as the current reveal (the reveal makes the next cell current), so in steady state an action is one
transaction, one base fee and 14,243 CU (e2e S14). Eight actions batched under one commit and one reveal share two
base fees, 1,250 lamports each. What FR-CCR still pays is time: each reveal waits for its commit window to close.

FR-CCR sizes: commit 307 bytes; reveal 1,471 bytes on devnet (v1 transaction, three finality-witness accounts included), 1,405 bytes on a one-validator localnet.
Suite v1 (SHA-256) cost 9,810 + 23,413 = 33,223 CU; the move to Keccak (see the paper, section 3.1) added about 5%.
End-to-end latency on devnet, press to final, measured 20 December 2026 from a client about 230 ms from the RPC:
6.12 s with an 8-slot window (standard tier), 4.75 s with a 4-slot window (fast tier), seven payments each. The
wallet used to take 8.0 to 8.5 s and 6.3 to 7.2 s; reusing the blockhash, confirming by subscription and reading
both views in one round trip took the 8-slot figure to 5.7 to 6.1 s. On edgenet, with an ML-DSA-44 fee payer, a
transfer takes 4.6 to 4.9 s. Logs and screenshots: `docs/evidence/devnet-latency-2026-12-20/` and
`docs/evidence/edgenet-speed-2026-12-20/`.

Measured again on 21 December 2026 after the devnet upgrade: 5.75 s at 8 slots and 4.62 s at 4 slots, and a hash-only
quick payment final in 1.90 s (111,936 CU, one transaction). On edgenet with an ed25519 payer: 3.43 s, 2.84 s and
0.55 s. Logs: `docs/evidence/devnet-2026-12-21/` and `docs/evidence/edgenet-2026-12-21-measure/`. Edgenet was reset after 22 December; its transactions before 24 December no longer resolve. Devnet's still do, and the 24 December runs (`docs/evidence/edgenet-2026-12-24/`, `docs/evidence/guard-2026-12-24/`) are the current edgenet evidence.

**The banded tree** (`docs/SKEWED-TREE.md`) gives attempt 0, the attempt almost every action uses, a one-node path:
48 bytes instead of 768, and a reveal of 5,918 CU instead of 12,453 at the same 2^16 attempts (load generator on a
local Agave 4.4.2, Pinocchio build, 20 accounts each, both counts include the generator's two compute-budget
instructions). Packed eight to a relayer transaction, banded reveals take 3,970 bytes and about 5,630 CU each.
Later attempts get longer paths (2b + 1 nodes in band b); they only happen under attack. Evidence:
`docs/evidence/checks-2026-12-20/`.

Wallet work per action (rebuilding one 2^16-attempt tree, cacheable): native Rust 0.29 s, WebAssembly 0.35 s,
plain JavaScript 12.4 s. Ship the WebAssembly core; the JavaScript wallet is a reference implementation.

Sources: Blueshift Falcon and Quorum figures as reported in K. M. Grey, "How Is Solana Preparing for Q-Day?" (Nov
2026) and quorum.cx; SLH-DSA from J. Yano, ePrint 2025/1741.

## A native SHAKE256 (SIMD-0788), computed

Each 48-byte hash is two `sol_keccak256` calls today (`H(x) = K(0||x) || K(1||x)[..16]`). SIMD-0788 proposes
`sol_shake256` with the same absorb cost as `sol_keccak256` (85 plus, per slice, the larger of 10 and half its length)
and a squeeze cost of `(out_len - 1) / 136 * 130 + out_len / 8`, which is 6 for 48 bytes. One call would then give the
whole 48-byte output. Applied to the exact slices a reveal hashes (head, leaf, 16 tree nodes, commitment), from the
formulas only, not run on a patched validator:

| Reveal | Hashing now | With `sol_shake256` | Saved |
|---|---|---|---|
| flat tree, `2^16` attempts, transfer | 7,118 CU | 3,673 CU | 3,445 (48%) |
| banded tree, attempt 0, transfer | 1,548 CU | 798 CU | 750 (48%) |

Against the measured Pinocchio action above (14,243 CU), the flat reveal would drop from 12,402 to about 8,960 CU and
the action to about 10,800, about 24% less; on Anchor about 14% less. Hashing is a little over half of a Pinocchio reveal,
so a native SHAKE256 helps, but it does not change the order of magnitude, and nothing else in the protocol needs it.
`sol_keccak_p1600` (SIMD-0579) helps us less: a tree node absorbs 161 bytes, over one 136-byte rate block, so it needs
two permutations (260 CU) plus the sponge's glue in the program, against 191 CU for one `sol_shake256` call. Moving to
SHAKE256 would be a new suite with new role tags, so it waits until the syscall is live, and accounts already enrolled
keep the Keccak-256 suite. The cost formulas are the ones published with the SIMD and its reference benchmark.
