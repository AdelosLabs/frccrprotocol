# What is checked, and what is assumed

FR-CCR is unaudited and runs on devnet only. This file says, for every claim we make, which tool checked it, against
what, and where the check stops. It follows the three questions of mlkem-native's SOUNDNESS.md: do the statements say
what we need, do the models match the system, and can the checkers be trusted.

## What is verified

| Property | Tool | Checked against | Where | Stops at |
|---|---|---|---|---|
| Lifetime safety bound (Theorem 1), quantum | Isabelle/HOL 2026, AFP Compressed_Oracles | a game model built from five kinds of step | `proofs/isabelle/next/Safety.thy` (`frccr_safety_bound`), `Game.thy` | the model; that the program and wallet use only those steps is a one-page reading, not mechanised |
| Finalized-target search, lifetime sum, exposure | Isabelle/HOL | Lie and Marsh's lemmas, re-proved | `Stopped_Target.thy`, `next/Lifetime.thy`, `next/Exposure*.thy`, `next/Routing.thy` | as above |
| Key term `4UQ/2^(kappa/2)` | Isabelle/HOL | a hybrid over keys | `next/Key_Hybrid.thy` | as above |
| Key term without the square-root loss: `sqrt(P_real) <= sqrt(P_ideal) + 2q/sqrt(K)` per account, so `P_real <= (sqrt(P_ideal) + 2UQ/2^(kappa/2))^2` over the hybrid | Isabelle/HOL | the same hybrid, with square roots of event probabilities and Minkowski's inequality | `next/Key_Sqrt.thy` (`keyed_oracle_sqrt`) | the chaining over U accounts is arithmetic, as for the row above |
| Key term for all accounts in one step: `P_real <= (sqrt(P_ideal) + 2Q sqrt(U)/2^(kappa/2))^2`, with the accounts' keys taken as one tuple key; needs only that each query point lies in at most `m` keyed sets, not disjointness | Isabelle/HOL | the search-form hybrid above, generalised to a multiplicity bound | `next/Key_Mult.thy` (`keyed_oracle_sqrt_mult`, `keyed_oracle_sqrt_accounts`) | the additive form follows: `P_real <= P_ideal + 6Q sqrt(U)/2^(kappa/2)` (`next/Key_Additive.thy`, `keyed_oracle_additive_accounts`, checked 14 Dec) |
| Event inclusion (Lemmas c and d): an accepted reveal of an unrequested action is an alternative head preimage, a Merkle collision or a fresh hit into the target set | Isabelle/HOL | the program's three acceptance checks, any hash functions, any run | `proofs/isabelle/events/Events.thy` (`unrequested_acceptance`) | that the program performs exactly these three checks is a reading of the reveal instruction; the encoding's injectivity is the A8 row of the research agenda |
| The seal: when the opening wallet fills its own window, a reveal of an unrequested action needs an H1 collision, even if the attempt's secret has leaked | Isabelle/HOL | the program's acceptance checks with the window holding only the owner's digests | `proofs/isabelle/events/Events.thy` (`sealed_window`) | that a sealed window holds only the owner's digests is the all-or-nothing transaction (e2e S20), not modelled |
| Collisions (Merkle term) | Isabelle/HOL | Unruh's `collision_finding_is_hard`, used as it stands | AFP | as above |
| Completion and the cost of freezing (Theorems 2, 3) | Isabelle/HOL | a discrete-time model | `next/Liveness.thy` | the model |
| Game hops and their composition, ledger with forks | EasyCrypt | classical random oracle model | `proofs/ec/*.ec` | classical only; the quantum case is the Isabelle row |
| Safety rules for any number of accounts and attempts | Tamarin 1.12 | symbolic model (perfect hashes) | `proofs/frccr.spthy`, runs in `proofs/out/` | no probabilities; leaves out recovery, deposits, batches, sessions |
| Several devices: an executed action carries the identifier it was requested with, an identifier executes at most once, colliding devices both execute | Tamarin 1.12 | symbolic model; devices, crashes and retries are owner rules fired as often as the adversary likes | `proofs/frccr.spthy` (`no_forgery`, `at_most_once`, `collision_both_execute`); NO_DEDUP and UNBOUND_RID attacked | the log is unbounded here; the bounded log is the next row |
| The 32-slot log: an identifier executes again only after at least 32 other executions | Isabelle/HOL | the ring buffer as the program writes it | `proofs/isabelle/log/Request_Log.thy` (`repeat_needs_n_between`) | that the program's lines match the model is a reading of 20 lines |
| Wallet decoding never panics; projection equals the ledger rules | Kani 0.68, CBMC 6.11 | the Rust source of `frccr-wallet` | `crates/frccr-kani` | bounded (unwind 50 to 70, small vaults); found an overflow on lying RPC input, fixed in 36ae2fe; re-checked 13 Dec on the fixed code: 9 of 10 harnesses verified, including `decode_only_valid_params`, which proves the decoder never returns parameters the program would refuse. `encode_decode_roundtrip` does not finish: CBMC runs out of memory (13.7 GB uncapped, and again at 14.5 GB with a shorter commitment list). The round trip is covered by the shared vectors and the end-to-end tests, not proven for every vault |
| Rust core and JavaScript wallet compute the same bytes | tests | `vectors/frccr-v2.json` | `crates/frccr-core/tests/vectors.rs`, `client/test/vectors.mjs` | the cases in the file: 16 steps, 256 accumulated cases, one trap, five refused encodings |
| WebAssembly wallet equals the JavaScript wallet | tests | each other | `client/test/wasm-parity.mjs` | the cases tested |
| Rust wallet inside an adversarial ledger | simulation | the program's rules transcribed from the source | `crates/frccr-wallet/tests/ledger_sim.rs` | 200 runs, not a proof |
| The deployed program behaves as specified | end-to-end tests | a local validator and devnet | `client/test/e2e.mjs` (37 checks, both wallets), `stake-demo.mjs`, `upgrade-demo.mjs`, `devnet-check.mjs` | the scenarios written |
| The bytes on devnet are this source | reproducible build | the deployed program | `docs/VERIFY.md`, `scripts/verified-build.sh` | one commit at a time |

No Isabelle, EasyCrypt or Tamarin file has an admitted step, a `sorry`, an axiom of our own or a skip option.
`proofs/evidence/scan.sh` checks this and the result is in `proofs/evidence/scan.png`.

## Do the statements say what we need?

Theorem 1 bounds the probability that the finalized chain executes an action its owner did not request, for every
adversary in the ledger quantum random oracle model, over the system's whole life, with no assumption that honest
transactions are ever included. That is the property a user relies on. The constants in the checked statement are
the ones the paper uses: collisions `2^-140.4`, fresh search `2^-143.8`, exposure `2^-147.4`, alternative head
`2^-219.4`, key `2^-144` at `kappa = 512`, for `U = 2^30`, `P = 2^71`, `K = 2^74`, `Q = 2^80`, `lambda = 384`.

A key derived from an Ed25519 seed has at most 256 bits of entropy. For such accounts the key term is that of a
256-bit key, about `2^-16` in this accounting. The figures above hold for fresh random 64-byte keys. A wallet made from a 12-word recovery phrase
has only 128 bits of entropy, so a key derived from it inherits that, whatever the key's length. Accounts that matter
should enroll fresh random keys.

## Do the models match the system?

Not mechanically. The link has three parts, and we say which is which.

- **Reading.** The program and the wallet are written with the five kinds of step the game allows. This is checked
  by reading, one page in the paper, Section 7.
- **Bounded checking.** Kani checks the wallet's decoder and its projection of account state against the ledger
  rules, on the Rust source, up to stated bounds.
- **Testing.** Shared vectors fix the bytes, the ledger simulation runs the wallet against a hostile chain, and the
  end-to-end suite runs the deployed program.

What is not done: a refinement proof from the Rust source to the Isabelle model. The plan is to keep the core crate
free of Solana types (it already is, apart from the hash call) and prove it in Lean through Aeneas.

## Can the checkers be trusted?

We rely on the Isabelle kernel and the AFP entry by Unruh, the EasyCrypt core and its SMT backends, Tamarin's
constraint solver, and Kani with CBMC. We wrote no axioms. The hash is modelled as a random oracle, and Keccak-256
behaving as one against quantum adversaries is an assumption, stated in the paper, Section 3.1. Finality, the RPC
provider, the encoding and execution of the chain enter as explicit error terms, not as proofs.

The RPC term deserves a sentence of its own. Rule D reveals only when every configured provider returns the same
finalized account, so one honest provider is enough. A wallet with a single provider trusts it completely: a provider
that lies about finality can make it reveal while the window is still open. The CLI warns in that case and takes more
providers with `--final-rpcs`. The program refuses any reveal before the close, and for
32 slots after it accepts one only with vote-account root slots proving the close final. A reveal it refuses has still
made the secret public, so these checks limit the damage of a lying provider rather than prevent it. Finality itself rests on
Alpenglow's BLS certificates, which are not post-quantum (paper, Section 10).

## The Falcon session verifier

Falcon-512 is never the root of an account. It signs only inside a session the owner granted with the hash-only key,
and Session.ec proves the session's cap, expiry, replay and revocation rules for an adversary who holds every session
key. So a fault in the verifier can lose at most the granted cap, and a verifier that panics fails the transaction;
neither touches the root. The verifier the programs run is our own crate, `crates/frccr-fnvrfy`, rewritten from
fn-dsa-vrfy to cost a third as much. That rewrite is the riskiest code in the repository, so it is checked in
layers, each against fn-dsa (Thomas Pornin's FN-DSA implementation) or FIPS 202, and no layer alone carries a claim.

| Property | Tool | Checked against | Where | Stops at |
|---|---|---|---|---|
| Each NTT butterfly never wraps a 64-bit word, and its outputs stay below the next pass's bound, for every input under the pass's bound | Kani 0.68, CBMC 6.11 | the Rust butterflies as the transforms call them | `crates/frccr-kani/src/fnvrfy_proofs.rs` (`fnvrfy_fwd2`, `fwd4`, `inv4`, `inv2`), all verified 14 Dec | the chain of bounds from pass to pass (q, 2q, 4q ... 10q forward; q, 4q ... 512q inverse) is checked by reading the pass list against the harness inputs, ten lines |
| Each butterfly's exact integer expression is the butterfly mod q | Isabelle/HOL 2026 | the expressions the Kani harnesses pin, as integers | `proofs/isabelle/fnvrfy/Butterflies.thy` (`fwd2`, `fwd4`, `inv4`, `inv2`, `s1`) | that the expressions are the code's is the Kani row above |
| The whole product (NTT, pointwise, inverse NTT) equals fn-dsa's for every input | test over a basis | fn-dsa-comm's `mq` functions | `crates/frccr-fnvrfy/tests/linearity.rs` (`--ignored`): all 262,144 pairs of basis vectors | complete, given the two rows above: both maps are bilinear over Z_q once nothing wraps, and two bilinear maps that agree on every basis pair agree everywhere. A wrong twiddle factor fails it (control run 14 Dec) |
| One Keccak round equals the FIPS 202 round, for every state and round constant | Kani | `round_reference`, a line-by-line transcription of FIPS 202 | `fnvrfy_keccak_round` | the round as written in the generated code; lane complementing is undone by `permute` and covered by the next row |
| The permutation and SHAKE256 equal the reference | tests | `permute_reference` and the sha3 crate | `crates/frccr-fnvrfy/tests/keccak.rs` | the states tested. The complement mask is a fixed set of lanes, so a mistake shows on any input |
| The signature decoder accepts exactly what fn-dsa accepts, with the same values | exhaustive test | fn-dsa-comm's `comp_decode` | `crates/frccr-fnvrfy/tests/decoder.rs` (`--ignored`): every 16-bit window at all 8 alignments, and every tail of 1 to 16 bits, 655,358 buffers. An off-by-one bound fails it (control run 14 Dec) | the decoder reads each value from a window of at most 16 bits and its state between values is the bit position, so these windows are all the cases one value can meet |
| The decoder never panics, and its norm is the sum of squares of what it returns | Kani | the Rust source | `fnvrfy_decode_never_panics` | 3 values in buffers of up to 8 bytes; the 512-value case is the exhaustive test |
| The compiled programs judge payments as fn-dsa does | differential on the built `.so` | fn-dsa-vrfy on the original public key | `crates/frccr-engine/tests/localnet.rs` (`z_the_built_program_judges_falcon_payments_as_fn_dsa_does`): 2,000 payments per program, valid, one bit of s2 or the nonce flipped, s2 randomised, a byte zeroed, the amount changed | the cases run; it covers what the host tests cannot, the compiler, the sBPF v3 target and the runtime. Both programs agreed on all 2,000 on 14 Dec |
| Rust, the verifier and the WebAssembly wallet agree on the session format | tests | `vectors/falcon-v3.json` | `crates/frccr-falcon/tests/vectors.rs`, `client/test/falcon-vectors.mjs` | the cases in the file: key derivation, prepared key, granted hash, message, signature, and three refusals including a trap in the last signature bit |
| End to end on a validator | tests | both programs | `client/test/e2e.mjs` S13 (12 checks), `localnet.rs` `a_falcon_session` | the scenarios written |

**Two changes to the protocol, and why they cost nothing.** The faster verifier changed two inputs, and each is
reduced to an assumption the protocol already makes.

- *The prepared key.* The owner grants `falcon_key_hash(prepared)`, where `prepared` is the public key h, multiplied
  by 1/512 mod q and stored as 512 integers, followed by SHAKE256(pk). A payment carries `prepared`, and the program
  verifies only after the hash matches. If the payment verifies under some `prepared'`, then `falcon_key_hash(prepared')`
  equals the granted hash, so either `prepared'` is the owner's own prepared key (and the signature is a valid FN-DSA
  signature under the owner's session key, since the verifier on a prepared key equals fn-dsa on pk: the rows above)
  or `prepared'` is a second preimage of the owner's granted hash. The granted hash is the suite hash cut to 32
  bytes, and the owner's prepared key is computed by the owner's wallet from a key it generated, so it is never
  attacker-chosen: finding `prepared'` costs about `2^256` hash calls classically and `2^128` with Grover, under the
  random-oracle model of Keccak that Theorem 1 already uses.
- *The short message.* The session key signs `falcon_session_msg`, the 48-byte suite hash of the program, account,
  epoch, counter, recipient and amount, not the fields themselves. A signature that the program accepts for fields F
  while the owner signed fields F' with F != F' needs either a Falcon forgery on a new message or a collision
  `h(F) = h(F')` in the 384-bit suite: hash-then-sign, under the same collision assumption. Domain separation keeps
  this message apart from every other use of the suite: its tag, `frccr.v3.falcon-session`, is used nowhere else.

What is not done: a proof that `ntt` and `intt_unscaled` call the butterflies with the twiddles fn-dsa uses. The
linearity test covers this completely for the code as it stands, but it is a test of 262,144 cases, not a proof, and
its completeness rests on the bilinearity argument above. FN-DSA's own security (a Falcon forgery being hard) is
assumed, as for any signature scheme; the session cap is what bounds the cost if it fails.

## Constant time

The program handles only public data, so it is not written to be constant time. The wallet handles the owner key and
attempt secrets. It derives them with Keccak, which has no secret-dependent branches or table lookups, and it never
branches on a secret. It does not compare secrets; it compares public roots and commitments. This is a property of the
code as written, not a machine-checked one.

A timing test in the style of dudect (`crates/frccr-core/tests/ct_dudect.rs`, run with `--ignored`) times the
functions that touch the key or a secret on a fixed input against random ones. On 13 December the largest Welch t was
2.54 over 200,000 samples each, below the usual 4.5 threshold. That is evidence for the native build on one machine,
not a proof; the WebAssembly path is not measured.

## Who did what

The protocol, its rules and the choice of what to prove are the author's. The author wrote parts of the code and of
the deployment and test scripts, ran builds and tests, and ran every devnet deployment and upgrade. The rest of the
code, the tests and the proofs were drafted with an AI assistant (Claude) from the author's design, reviewed by the
author, and accepted only when a checker accepted them: the Isabelle kernel, EasyCrypt, Tamarin, Kani, the compiler
and the test suites. Statements were reviewed by the author before any proof was attempted, because a checker proves
what it is given. Each proof has a broken counterpart that must fail, so a proof that passes for the wrong reason is
caught.
