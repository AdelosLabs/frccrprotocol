# Lean 4 model

The program's state machines in Lean 4, ported from the EasyCrypt files in `../ec`. Core Lean only, no Mathlib, so it
builds in seconds from a clean machine: `lake build` (toolchain pinned in `lean-toolchain`).

| File | Ported from | Theorems |
|---|---|---|
| `Frccr/Session.lean` | `Session.ec` | `outflow_bound` (session transfers never exceed the caps granted, over any schedule), `revoked_spends_nothing`, `accepted_before_expiry`, `falcon_no_replay` |
| `Frccr/Claim.lean` | `Recovery.ec`, `Claim.ec` | `recovery_only_rotates`, `owner_cancels`, `finish_waits`, `silence_or_cancel`, `finish_needs_silence`, `claims_cost_attempts`, `frozen_executes_nothing`, `frozen_stays`, `recovery_reasons`, `current_track_only` |

Every property has a broken twin: the same machine with one check taken out, and a concrete schedule, checked by
`decide`, on which the property fails. A model that proves its properties and also proves its twins wrong is testing
the checks that matter, not passing by accident.

| Twin | Check removed | What goes wrong |
|---|---|---|
| `twin_no_cap` | the cap check on a transfer | a grant of 5 lets 6 out |
| `twin_no_ctr` | the Falcon counter check | one counter value is accepted twice |
| `twin_no_reset` | the reset on revoke | the revoked key spends again |
| `twin_no_cancel` | the owner's cancel | a claim finishes although the owner acted during the wait |
| `twin_no_wait` | the wait before finishing | a claim finishes in the slot it opened |
| `twin_no_spare` | the spare recovery attempt | claims alone burn every recovery attempt |

No `sorry`, `admit` or axiom anywhere (`grep -rn "sorry\|admit\|axiom" Frccr/`).

Next: the guard's hold and veto (`HoldVeto.ec`) and the ledger rules; then Kani on the program's own state step
(`../../crates/frccr-kani`); after launch, Aeneas to prove the Rust step refines this model.
