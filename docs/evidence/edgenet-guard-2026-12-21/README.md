# The guard on Solana edgenet, 21 December 2026

The FR-CCR program at 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe on edgenet (edgenet.solana.com) was upgraded to
the guard build (commit 9b3bf3e, sBPF v3, 334,336 bytes) in transaction
DnQEwdYAuTUAz7NYSY1rfpt7YT54sdBAuSP1ZtYjTPm2wH3pW3pDMKAKoMbzPioK8b5eckYG1DLDtAHiXCsWWsL, slot 1,582,981. The bytes on
chain were dumped and match the local build (SHA-256 04c3951ba2dc757e...).

client/test/guard.mjs then ran against edgenet, 36 of 36 checks passing:

- G1 to G5 (policy, held actions, vetoes, guardians, duress) with accounts tagged as edgenet accounts, so under the
  real rules. G1 ran on its own and printed 8/8 (not saved to a file); run-g2-g6-edgenet-tag.log holds G2 to G5.
- Under the real rules a recovery claim waits 1,512,000 slots, and an heir must wait at least as long, so the test's
  40-slot heir is refused (6011, as it should be). G6 to G10 ran with accounts carrying the local test tag, whose
  recovery wait is 30 slots: run-g6-g10.log, 17/17.

Measured on edgenet: a hash-only Winternitz quick payment lands in one transaction at 124,118 CU, and a queue of three
actions, each later commitment riding in the reveal before it, finished in 8.1 s. Edgenet finalizes with no lag behind
the processed slot (Alpenglow), at about six slots a second.
