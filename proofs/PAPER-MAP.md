# Paper to checked proof map

Every Fact, Lemma and Theorem of `frccr.tex`, with the file and theorem that checks it now. Isabelle files are in
`proofs/isabelle/` (session FRCCR_QROM) and `proofs/isabelle/next/` (session FRCCR_Life); EasyCrypt in `proofs/ec/`.
None has a `sorry`, `oops`, `axiomatization` or `quick_and_dirty`.

| Paper item | Checked by | Notes |
|---|---|---|
| Fact 1, finalized-target search (LM Lemma 1) | `Finalized_Target.thy` `finalized_target_search`; `Stopped_Target.thy` | our constants: (b + (5(q+1)sqrt k + 6)/sqrt N)^2 <= 3b^2 + 75(q+1)^2 k/N + 108/N |
| Fact 2, lifetime accounting (LM Cor. 3) | `next/Lifetime.thy`; `next/Safety.thy` `fresh_hit_lifetime` | |
| Fact 3, exposure (LM Lemma 2) | `next/Exposure.thy`, `next/Exposure_Bridge.thy`, `next/Routing.thy` `alt_head_search` | stopped hybrid, <= 4T^2 per attempt |
| Fact 4, collisions | AFP `Compressed_Oracles` `collision_finding_is_hard` (Unruh) | 12(q+154)^3/N |
| Fact 5, output recording | subsumed by Fact 1 (the 6/sqrt N term covers E_pre and E_post together) | |
| Fact 6, keyed oracle as PRF | `next/Key_Hybrid.thy` `keyed_oracle_indistinguishable` | loss U * 4Q/2^(kappa/2), NOT U(Q+1)^2/2^kappa |
| Lemma a, Rule D | `ec/Ledger.ec` `ledger_bound`; Tamarin model; `next/Branch_Local.thy` | the quantum side: the reveal may depend on the secret only on branches already cut |
| Lemma b, closure | `ec/Ledger.ec`; Tamarin | classical |
| Lemmas c, d, the case split | `isabelle/events/Events.thy` (`merkle_binding`, `dead_credentials`, `unrequested_acceptance`, `honest_digest_opens_to_request`); also `ec/Protocol.ec`, `ec/Ledger.ec` | event inclusion for any three hash functions and any run, given an injective encoding (game step G6) |
| Lemma c, Merkle half, banded tree (docs/SKEWED-TREE.md) | `isabelle/banded/Banded.thy` (`banded_binding_band`, `banded_binding_tail`; broken twin `broken_twin_spine_without_band_root`). Structure: `crates/frccr-kani/src/banded_proofs.rs`. EasyCrypt Merkle module: not yet restated |
| Theorem 1 | `next/Safety.thy` `frccr_safety_bound` | assembly of the above |
| the routed oracle is the real one | `next/Game.thy` `real_is_routed_on_average`, `gadget_is_routed_query`, `run_ops_subst` | exact, no approximation |
| game hypotheses keeps, agree, kill | `next/Game.thy` `game_fresh_hit`, `game_kill`, `zero_run_inv` | for every program built from the step kinds |
| Theorem 2, completion | `next/Liveness.thy` `completion_timing` | |
| Theorem 3, freezing cost | `next/Liveness.thy` `freezing_cost`, `freezing_time`, `deposit_closed_form` | paper figure 64,749,312 checked as `deposit_paper_figure` |
| wallet decoding and projection | `crates/frccr-kani` (Kani 0.68, CBMC 6.11) | VERIFIED: decode never panics, short input refused, reveal window = program's, frozen stays, death rules, idempotent. FOUND: a lying RPC vault overflows `project` (shift, adds) and `decide` (close slot); fix in `proofs/wallet-overflow-fix.patch`, passes all wallet tests, not applied (wallet frozen for the kappa decision) |

## What changes in the paper

1. Theorem 1's statement takes our checked constants. The key term changes shape: U * 4Q / 2^(kappa/2), from the
   hybrid, instead of c_prf U (Q+1)^2 / 2^kappa. With the paper's parameters (U = 2^30, Q = 2^80):
   - kappa = 384: key term 2^-80. This becomes the headline and is weaker than the paper's 2^-194.
   - kappa = 512: key term 2^-144.
2. The hash terms with our constants (lambda = 384, P = 2^71, K = 2^74, Q = 2^80):
   fresh exposure 2^-147.4, fresh search 2^-143.8, collision 2^-140.4, alternative head 2^-219.4.
   The headline is the collision term, about 2^-140 (the paper said 2^-144).
3. Section "Machine-checked evidence": the sentence "Two things are not machine-checked: liveness ... and the
   quantum versions of these bounds" goes. Replace it with this table.
4. The concrete-security paragraph and Table 2 (lines 371 and 664-665) take the numbers in 1 and 2.

## Still open, stated plainly

- That the FR-CCR program and wallet are written with the game's step kinds: a one-page reading of the protocol,
  not a mechanised translation.
- The classical event inclusion (Lemmas c, d) is checked in EasyCrypt, not again in Isabelle.
- eps_fin, eps_rpc, eps_can, eps_state stay assumptions about the chain and the providers.

## Session keys (A4 parts 3 and 4, 13 December 2026)

| Paper | Checked as |
|---|---|
| Section 8, Session keys: outflow never exceeds the granted caps, whatever the signature scheme | `outflow_bound` in proofs/ec/Session.ec |
| revocation and rotation stop spending until the next grant | `revoked_spends_nothing` (via `ended_stays`) |
| a transfer executes only before its grant's expiry | `accepted_before_expiry` |
| a Falcon counter value is accepted at most once | `falcon_no_replay` (via `ctr_mono`) |

## A parameter choice still open

kappa = 384 as deployed (headline 2^-80, key term), or kappa = 512 (headline about 2^-140, collision term; a change to
`crates/frccr-wallet` and the program's key length).

## Batches and recovery (A4 parts 1 and 2, 13 December 2026)

| Paper | Checked as |
|---|---|
| Section 8, Batches: the executed action is the requested one, a batch item for item; undecodable bytes execute nothing | `batch_items_exact`, `refused_is_not_forged` in proofs/ec/Batch.ec (given the codec round trip: tests, Kani harnesses `action_roundtrip_*`) |
| Section 3, death rule: the recovery track only rotates | `recovery_only_rotates` in proofs/ec/Recovery.ec |
| the main track executes only in main mode; frozen executes nothing | `current_track_only`, `frozen_is_final` |
| recovery and frozen are reached only after A deaths per track | `modes_cost_attempts` |
