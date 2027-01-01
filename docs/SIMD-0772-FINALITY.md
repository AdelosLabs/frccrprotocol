# The finality guard and SIMD-0772

Status: plan, 20 December 2026. SIMD-0772 is a draft (ready for review on 16 December 2026, not yet approved by Anza
or Firedancer, no activation date).

## What the guard does today

A reveal releases the attempt's secret, so the program accepts it only once the close of the attempt's window is
final: some vote account passed as a witness must show a `root_slot` at or past the close
(`programs/frccr/src/lib.rs`, `vote_root`). Since Alpenglow the runtime writes `root_slot` only when it processes a
verified finalization certificate. If no witness proves it, the reveal is still accepted `FALLBACK_SLOTS` (32 slots,
about 13 seconds) after the close, capped at half the reveal phase, so a leader that drops certificates can delay a
reveal but never freeze the account.

**What the on-chain check is, and is not.** It checks that each witness is owned by the vote program, never how much
stake stands behind it, and it gives way to the fallback after 32 slots in any case. So it does not decide safety. It
keeps an honest reveal from landing before the close is final on the ordinary path, and it makes an early reveal
take some work. The protection is in the wallet: Rule D releases the secret only when every provider it reads agrees,
at finalized commitment, that the close is final (`frccr_wallet::Wallet::decide`; `exec_once` and `ledger_bound` in
`proofs/ec/Ledger.ec` take the wallet's view of finality as their assumption, not the program's check). An attacker
who controls a vote account with no stake, or who waits out the fallback, gains nothing unless the wallet also
releases early. Weighing witnesses by stake on chain would need the stake history of the epoch, which a program cannot
read today; SIMD-0772's record, which carries the 60% stake threshold itself, is the way to close it (below).

The parser knows three vote-state layouts (V1_14_11, V3, V4). Anything else, and anything truncated or out of range,
proves nothing (`finality_tests::unknown_or_damaged_layouts_prove_nothing`), so a reveal then waits for the fallback.
A layout change makes the guard slower, never unsafe.

## What SIMD-0772 changes

SIMD-0772 adds a second vote with ML-DSA-44 over blocks Alpenglow has already finalized. A block counts as
post-quantum final once validators holding at least 60% of stake sign it, in its epoch and the next. An epoch without
a proof stops later blocks from counting. The existing votes, and the signatures on transactions, are unchanged.

For FR-CCR this matters in one place. Today's certificates are classical (BLS) signatures. An attacker who can forge
them could make the runtime believe a slot is final when it is not, and get the owner's wallet to reveal early. The
wallet's own Rule D (all providers must agree on the finalized view) and the seal (filling the window) already make
that hard. A post-quantum proof of finality makes it impossible without breaking ML-DSA-44 as well.

## Update, 31 December 2026: Afterglow

Blueshift's Afterglow puts a post-quantum finality record on chain without a protocol change: Falcon-512 checkpoints
from 60% of stake every 64 slots, in one account. The wallet side of step 4 below is built against it as
quantum-strict release. The program side (step 2) and vote witnesses weighed by stake, with Blueshift's epoch-stakes
program, are deployed on devnet since 1 January 2027 (verifiable build `12af4797...`). Whichever record ships, SIMD-0772 or Afterglow, goes behind
the same contract: the highest slot it proves, or None.

## The plan

1. **Now (done).** Keep the guard fail closed: unknown layouts prove nothing, and the fallback is the slow, safe
   path. Tests pin this down.
2. **When the format is merged.** Add a second reader for the post-quantum finality record, whatever the accepted
   SIMD exposes (an account or a sysvar), with the same contract as `vote_root`: return the highest slot it proves,
   or None. Shared vectors and tests for each malformed case, as for the vote states.
3. **Policy.** A witness is accepted if *either* reader proves the close final, until the post-quantum proof is live on
   mainnet for a full epoch. Then the program, through a normal upgrade, requires the post-quantum reader whenever the
   cluster produces those proofs, and falls back to the 32-slot wait (not to the classical reader) when it does not.
   Under a quantum adversary the fallback rests only on time, which is the right failure.
4. **Wallets.** The wallet's release rule (Rule D) moves to "finalized and post-quantum final" in the same release, so
   both sides of the reveal agree.
5. **Never.** No reveal is accepted on a classical certificate alone once the post-quantum record is required, and no
   layout is guessed before it is final.

## What it does not change

SIMD-0772 does not protect account keys (FR-CCR does that with hashes) or the network's liveness, and transactions
inside a final block are still signed with today's schemes. FR-CCR's authorization never relies on those signatures:
the fee payer is only a relayer.
