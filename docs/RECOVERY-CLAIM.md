# Recovery claim: a lost everyday key is not a lost account

Added 14 December 2026 (programs/frccr `recovery_claim`, `recovery_finish`).

## The gap it closes

Before this change the recovery key could act only once the main track was exhausted: all 2^a attempts of the
current cell dead. An owner who simply lost the everyday key had to burn those attempts to reach the recovery track.
On the devnet parameters (a = 16, deposits doubling every 256 attempts up to 1,024 times d0) that is about 45 days and
far more SOL in deposits than any ordinary holder has, so a lost everyday key was in practice a lost account.

## The rule

1. While the account is on its main track, the recovery key may start a claim: it reveals the credential of the
   recovery track's current attempt (i, j) directly, with no commitment. The only effect is to record `claim_at`, so a
   copy of the secret taken from the mempool can only submit the same claim. The attempt is retired in the same step
   (rec.j + 1), so that credential is never current again, and a claim is refused if it would use the cell's last
   attempt, which is kept for the rotation.
2. Any action the main track executes before the wait is over cancels the claim (`claim_at = 0`). The wallet offers
   this as one button and sends a no-op.
3. After RECOVERY_DELAY_SLOTS (1,512,000 slots, about 7 days at 400 ms) anyone may call `recovery_finish`: the account
   moves to its recovery track, any open main-track attempt is dropped (its deposits stay in the account) and the
   session ends. From there the existing rule applies: the recovery key may only rotate.
4. One claim at a time. Exhaustion of the main track and every rotation also clear a pending claim.

Accounts carrying the local validator's cluster tag (SHA-256 of "solana-localnet") wait 30 slots instead, so tests
run in seconds. The tag is committed in the account's parameters, so a devnet or mainnet account cannot carry it.

## What it does and does not change

- A thief with the recovery card alone cannot take the account while the owner's device is alive: the owner has a
  week to press Stop. The right follow-up is a rotation from the main key, which also replaces the recovery key.
- A thief with the everyday key can still spend and can cancel claims. That was true before and is the nature of a
  single everyday key.
- A thief with the card can make the owner cancel repeatedly; each claim spends one recovery attempt and each cancel
  one main action. Rotating from the main key ends it.
- Layout: `claim_at` is 8 bytes after the session. Older accounts are grown by the existing permissionless `migrate`;
  the bytes it adds are zero, which reads as "no claim". The engine now migrates before any request.
- Cost: the Falcon session payment differential on the local validator measured 218,742 to 228,555 compute units
  before the change and 218,826 to 228,695 after, with all 2,000 payments judged as fn-dsa judges them.

## Evidence

- crates/frccr-engine/tests/localnet.rs
  `a_lost_everyday_key_is_recovered_after_the_wait_and_the_everyday_key_can_cancel`: claim, refusal of a second claim,
  cancel by the everyday key, a new claim, refusal before the wait, finish after it, rotation by the recovery key,
  then a payment with the new keys. The existing exhaustion, rotation, session and transfer tests pass unchanged.

## Not yet covered

- The EasyCrypt recovery model (Recovery.ec) and the Isabelle and Tamarin models predate the claim.
- programs/frccr-fast (the Pinocchio build) does not have the claim yet.
- The devnet program must be upgraded before any wallet can use it.
