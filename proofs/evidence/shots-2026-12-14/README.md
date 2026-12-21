# Results, 14 December 2026

Each picture is the real output of the command in its title bar, run on 14 December; the text it was made from is in
`../raw/2026-12-14/`. Home paths and RPC keys are masked, nothing else is changed.

| Shot | What it shows | Figures |
|---|---|---|
| devnet-falcon.png | A Falcon-512 session on the deployed devnet program: grant through the hash-only key, pay, and four refusals | 7 of 7; payment 218,933 CU in one transaction; replay 6022, changed amount 6023, bent key 6019, over cap 6021 |
| differential.png | The built program judges 2,000 Falcon payments exactly as the fn-dsa reference does | 2,000 of 2,000 agree, 344 accepted; 208,961 to 218,708 CU |
| rpc-audit.png | Three RPC providers checked against each other on mainnet since 13 Dec | 1,883 rounds; 5,243 finalized answers judged per provider, 0 wrong (p < 5.72e-4 at 95%); 1,794 block comparisons, 0 disagreements |
| isabelle-events.png | Event inclusion (G6), the tighter Merkle target (A6, first half) and the sealed window, checked | FRCCR_Events builds in 46 s |
| isabelle-life-box.png | The key term for all accounts in additive form (A3), checked on a 16 GB box | FRCCR_Life builds clean, exit 0 |
| proof-scan.png | No admitted steps in the Isabelle proofs | 0 sorry/oops/axiomatization; 138 lemmas and theorems; 5,339 lines |
| audit.png | Every check in tools/audit/run.sh, each scanner with a control that must fire | AUDIT PASS |
| ct-wasm.png | Timing of the WebAssembly wallet on secret inputs (dudect style) | label |t| 3.49 over 18,000 samples, Falcon signing 1.03; threshold 4.5. Key generation shown as a spread (a rejection loop) |

Earlier: `../kani.png` and `../scan.png` (12 December), the Kani run of the verifier and wallet harnesses.
