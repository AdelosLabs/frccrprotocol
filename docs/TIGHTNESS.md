# Which terms of the safety bound are real

Theorem 1 (paper, Section 5) bounds a forgery by a sum of terms. A term is *tight* when some attack reaches it up
to a constant, and an *artefact* when the best attack we know is much weaker than the term, so the term comes from
how the proof charges events rather than from a real weakness. Artefacts matter because the 384-bit hash is sized
by the largest term. This note gives, for each term, the best attack we know and the gap between them. Nothing here
changes a checked statement; the last section says what proof change would remove the largest artefact, and that
proof is not written.

Notation as in the paper: `Q` total queries, `Q_b` queries to oracle `H_b`, `U` honest accounts, `P` attempt
credentials, `K <= M P` eligible commitment digests, `λ = 384` digest bits, `κ = 512` key bits.

## Term by term

| Term | What it charges | Best attack we know | Success of that attack | Verdict |
|---|---|---|---|---|
| `4UQ/2^{κ/2}` and the `2Q√U/2^{κ/2}` search form | finding an owner key (the PRF hop) | multi-target Grover over the `U` keys | about `Q^2 U / 2^κ` | tight up to the constant 4; negligible at κ = 512 (2^128 queries and 2^40 accounts give 2^-216) |
| `c_coll (Q_2+1)^3 / 2^λ` | any collision of `H_2`, the Merkle hash, among charged evaluations | a forgery through the tree needs an input that hashes to an **honest** node at the same position (the node encoding carries epoch, track, cell, level and index), which is a second preimage of a fixed target, not a free collision. Grover on that target | about `Q_2^2 / 2^λ` per position, `Q_2^2 / 2^λ` in total since a query fits one position | **artefact**: the proof charges every collision, including ones between two adversarial inputs that no verifier would accept. Gap `Q_2` (2^128 at Q_2 = 2^128) |
| `c_h P (Q_head+1)^2 / 2^λ` | an alternative preimage of some attempt's head | Grover for a preimage of one head; the head's input carries that attempt's context, so each query aims at one head | about `Q^2 / 2^λ` (the attacker can split queries among heads, and `Σ q_u^2 <= Q^2`) | partly artefact: the factor `P` comes from a union over heads, which context binding makes unnecessary for an attacker. Gap up to `P` |
| `3 c_co K Q_1^2 / 2^λ` | a fresh `H_1` point landing in the eligible commitments | Grover for a second opening of one of the `M` commitments of one attempt (also context bound) | about `M Q^2 / 2^λ` | partly artefact: gap up to `P` (from `K = M P` to `M`) |
| `8ℓ / 2^λ` | retained checks | none needed | `ℓ / 2^λ` | tight and negligible |
| `ε_fin`, `ε_rpc` | finality reports | a lying provider, or a reorg | measured, not computed (tools/rpc-audit) | not cryptographic |
| `ε_can`, `ε_state` | canonical encoding, honest state | a codec bug | checked: Kani and the encoding tests, A4 Batch.ec | not cryptographic |

Constants are left out of the verdicts: `c_co = 10` (Chung, Fehr, Huang and Liao) and the collision constant are
universal and do not move the exponents.

## What follows

At `λ = 384` the collision term is the one that sets the size: at `Q_2 = 2^128` it is `2^{384} / 2^{384}`, so 384
bits buy exactly 128 bits of collision margin and nothing to spare. Every other term is a square in `Q`, and at
`Q = 2^128` with `P = 2^32` the largest of them is `2^{256+32} / 2^{384} = 2^-96`.

So if the collision term were replaced by what the attack actually reaches, the hash could shrink: the remaining
terms give 128-bit security at `λ ≈ 256 + log P + a few bits`, which is the "near 288 bits" estimate, and the
cost table in PHYSICAL-COST.md (Bernstein: quantum collision search is no cheaper than classical parallel search
once hardware is counted) says the same from the cost side. That is what E10 (an economy suite) would spend.

## The proof change it would take (sketch, not written or checked)

Lemma C (paper, Section 5) says an accepted reveal either uses the honest secret, an alternative preimage of the
head, or "an `H_2` collision between two charged evaluations". The tighter version would say: the path's first
divergence from the honest path is an adversarial `H_2` input, at a position fixed by its encoding, whose output
equals the honest node at that position. The honest nodes are fixed at registration and form a target set of size
at most `2P`, so the finalized-target search lemma (Fact 1, the one Lemma D uses for commitments) applies with `K_tree <= 2P` targets
and gives `3 c_co (2P) Q_2^2 / 2^λ` in place of `c_coll (Q_2+1)^3 / 2^λ`.

The obstacle to check first: Fact 1 needs the targets to be fixed before the adversary's queries that
hit them, with the honest evaluations charged and retained. Honest nodes depend on the heads, which depend on the
secrets, so the cut structure of Fact 1 has to be laid out per tree; that is the work, and it belongs in EasyCrypt
next to the existing hops (proofs/ec), with a negative check that the old collision term is no longer used.

14 December: the deterministic half is checked. `proofs/isabelle/events/Events.thy` (`merkle_binding_target`) shows that
a forged path that reaches the honest root hits the honest node at a position its own encoding fixes, with an input
that differs from the honest one there. What remains is the probabilistic half: the cut layout that lets Fact 1 take
those nodes as its targets.

Until that proof exists, λ stays at 384 and the paper's bound stands as stated.
