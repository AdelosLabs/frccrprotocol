# The quantum search terms in Isabelle/HOL

The game hops in `../ec` are checked in the classical random oracle model. This folder checks the quantum
search behind two terms of the paper's Theorem 1, in the compressed-oracle formalization by Dominique Unruh
(Archive of Formal Proofs, entry `Compressed_Oracles`, BSD licence).

| Paper term | Checked statement | Where |
|---|---|---|
| Merkle (collision) term, `c_coll (Q_2+1)^3 / 2^lambda` | `collision_finding_is_hard`: q quantum queries output a collision with probability at most `12 (q+154)^3 / N` | AFP, `Collision.thy` |
| Commitment term, search for a fresh value landing on one of K digests | `set_finding_is_hard`: q queries output an x with `h x` in a fixed set S with probability at most `(5 (q+1) sqrt |S| + 6)^2 / N`; `set_finding_is_hard_simple`: at most `(50 (q+1)^2 |S| + 72) / N` | `Find_Set.thy` |

`Find_Set.thy` is Unruh's `Find_Zero.thy` with the single target 0 replaced by a set S of outputs. Three things
change: the invariant is "no value of the database lies in S", one query loses at most `5 sqrt(|S|/N)` of it
(`preserves_no_hit'`, from the AFP's `preserve_query1'_simplified`), and the last step goes from "no output in S"
back to the adversary's output.

Not covered here: the rest of Lie and Marsh's finalized-target lemma (the targets are fixed at the cut after the
adversary may already have queried, so the database may start bad; the checked search starts from an empty
database and a set fixed in advance), the exposure, output-recording and keyed-hash facts, and how the terms add
up in the proof of Theorem 1. Those stay on paper.

## Checking it

Isabelle2026 and the AFP release of 7 December 2026, with the AFP registered as a component:

    isabelle build -b Compressed_Oracles          # once: builds HOL-Analysis, Registers and the AFP entry
    isabelle build -d . FRCCR_QROM

The first command takes hours on a small machine (HOL-Analysis is most of it).

## Checked on 12 December 2026

`FRCCR_QROM` builds with exit 0 on Isabelle2026 and the AFP release of 7 December 2026 (4 threads, 16 GB; the
session itself checks in under 30 seconds once Compressed_Oracles is built). No `sorry`, `oops`, axioms or
quick-and-dirty options; all five lemmas are proved, ending with `set_finding_is_hard` and
`set_finding_is_hard_simple`. Log: `remote/vultr-build-2026-12-11-1938.log`.

The first build failed on steps that the adapted proofs had taken for granted under an older simplifier, each a
small gap with the same mathematics:

- line 31 and line 80: an element of `Some ` S` that is also in a map's range, against a disjointness assumption
  (`metis disjoint_iff imageI rangeI`, `metis disjoint_iff ranI`);
- line 82: the opposite case, `auto` now closes the step alone, so the extra `metis` was dropped;
- line 93: `card (- Some -` (- Some ` S)) <= card S`, with `vimage_Compl` added so the set reduces to `S`;
- line 356: `y + h x + h x = y`, from the locale's `y_cancel` once `add.assoc` groups the two `h x`;
- line 385: `5 + 5q` against `5q + 5` (`add.commute`);
- line 407: `(5q + 5)^2 = 25 (q + 1)^2` (`power2_eq_square algebra_simps`).

The file as first written is kept as `remote/Find_Set.before-fix.thy`.
