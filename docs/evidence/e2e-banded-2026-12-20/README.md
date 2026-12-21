# End to end on banded accounts, 20 December 2026

`client/test/e2e.mjs` with `BANDED=1`, each scenario group on a fresh local validator (Agave 4.4.2).

| run | result |
|---|---|
| Anchor, JS wallet, banded | 56 of 56 |
| Anchor, WASM wallet, banded | 55 of 56; the failure was S13's replay check, from the blockhash-reuse bug (784383d) |
| Pinocchio, JS wallet, banded | 55 of 56; S9 saw no reveal within 90 s under load |
| Anchor, JS wallet, flat (control) | 57 of 57 |
| rerun: Anchor, WASM, S12 to S15, with 784383d | 21 of 21: the replay is refused by the program (6022, SessionReplay) |
| rerun: Pinocchio, S19, S20, S8, S9 hardened | 12 of 12: recovery refused (6013) and the recipient received nothing |

S9 was hardened after its failure: it tries to move 1,000,000 lamports (1 lamport would fail on rent whatever the
program did), checks the recipient's balance independently of timing, and prints its diagnosis when it fails.
Logs in `logs/`, rendered with `tools/evidence/shot.mjs`.
