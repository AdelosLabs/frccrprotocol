# What a freeze costs, and who pays

13 December 2026. Parameters as deployed: `A = 2^16` attempts per cell, `M = 8` digests per window, deposit
`d(j) = 0.001 SOL × 2^min(⌊j/256⌋, 10)`, `D_com = 8` and `D_rev = 150` slots, so one attempt lasts `W = 158` slots,
about 63 seconds (57 an hour, 1,367 a day).

## The problem this answers

In first-seen commit-reveal, such as the Fawkescoin-style soft fork Tadge Dryja proposed on bitcoindev in May 2025,
the valid spend is the one matching the first commitment for an output. An attacker who posts any commitment for that
output first freezes it for good, for the price of one transaction. Replies in that thread named the commit phase as
the weak point. FR-CCR changes three things: a window admits `M` digests, so junk cannot displace the owner's; an
attempt with no accepted reveal dies and the next one begins, so junk costs a delay, not the account; and every
commitment carries a deposit that is paid to the account when the attempt dies.

## Two ways to burn an attempt

A burned attempt is one that dies without the owner's action executing.

Figures here are for the upgraded program, where the commitment that opens a window pays `M · d(j)` (E1; the
history is below the table).

**Junk.** The attacker opens the window (`M · d(j)`) and fills its other `M − 1` places before the owner's lands:
`(2M − 1) · d(j)` per attempt, all of it paid to the account. This is Theorem `thm:freeze` in the paper, which
assumes the owner's transactions are included.

**Censorship.** The attacker opens the window with one digest (`M · d(j)`, paid to the account) and pays the leaders of
the window to leave the owner's commitment out. Solana leaders hold four consecutive slots, so an 8-slot window,
less a slot for the owner to notice it opened, spans at least two leaders. A leader that drops a transaction gives
up its fee, so each must be paid at least the owner's priority tip `t`. Leaders the attacker controls itself cost
nothing; with stake share `σ` the expected bribe is `2 (1 − σ) t`. Per attempt: `M · d(j) + 2 (1 − σ) t`.

If the owner's commitment gets in first, neither route works for that attempt. Filling the window then changes
nothing, and the attacker would have to censor the reveal for the whole 150-slot reveal phase, about 38 leaders.

| Attempt | Junk route | Censorship route, tip 0.0001 SOL | Censorship route, tip 0.01 SOL |
|---|---|---|---|
| `j = 0` | 0.015 SOL | 0.0082 SOL | 0.028 SOL |
| `j ≥ 2,816` (deposit at its cap) | 15.36 SOL | 8.19 SOL | 8.21 SOL |

So the attacker pays `M · d(j) + min((M − 1) · d(j), 2 (1 − σ) t)` per attempt, at least `M · d(j)` either way. Before 13 December the floor that held even under censorship was one
deposit per attempt, `S(A) = 64,749 SOL` a track, because a censor only needs one commitment to open each window.
The program now charges the commitment that opens a window `M` deposits (e2e S18), so the
floor under censorship is `M · S(A) = 517,994 SOL` a track. That is the checked theorem `freezing_cost` in
`proofs/isabelle/next/Liveness.thy` with `m = M`. The owner's own opening commitments pay the same, into its own
account, so honest use costs nothing extra beyond briefly holding `M · d(j)` (0.008 SOL at the standard tier).
The figures below hold once the upgraded program is deployed; the program on devnet before that charges one deposit.

## How long, and how much

| Period of continuous attack | Deposits paid into the owner's account |
|---|---|
| First day (1,367 attempts) | 86 SOL |
| Second day | 3,432 SOL |
| Each later day | about 11,200 SOL |
| One track exhausted (47.9 days): the account moves to its recovery key | 517,994 SOL |
| Both tracks exhausted (95.8 days): the account freezes | 1,035,988 SOL |

Three facts make these numbers lower bounds on a much harder task:

1. **One success resets the attacker.** An executed action sets the attempt index back to 0 (the program,
   `t.j = 0`). Exhaustion counts attempts within one cell, so the attacker must deny every attempt, without a gap, for
   47.9 days per track. A single inclusion of the owner's commitment, followed by a reveal that lands anywhere in its
   150-slot phase, sends the attacker back to the start, and the deposits back to 0.001 SOL.
2. **The attacker funds the victim.** Every deposit goes into the account under attack.
3. **A censored owner pays nothing.** A transaction left out of a block costs no fee and no tip. The owner's
   deposits, when it does commit, also go into its own account. What the owner loses is time.

## What the owner controls

- **The tip.** The censorship route costs the attacker `2 (1 − σ) t` per attempt, every attempt; the owner pays `t`
  once, only when it is included. Raising the tip raises the attacker's running cost without raising the owner's.
- **The window length.** A longer `D_com` spans more leaders, so more bribes per attempt (`⌈(D_com − 1)/4⌉`
  leaders), at the price of latency. `D_com = 8` guarantees two.
- **Being first.** A wallet that commits as soon as it has a request makes the attacker censor 150 slots of reveal
  instead of 8 slots of commit for that attempt.
- **Pipelining.** A wallet that pipelines (the next request's commit in the current reveal's transaction) is first in
  attempt 0 of every cell after its first action: its commit opens the window in the same transaction that makes the
  cell current, so no one can open it before the owner. Only later attempts in a cell fall back to the cases above.

## Is a freeze ever worth it?

This is not a symmetric war of attrition. The owner has nothing to concede and pays nothing while it waits: its
censored transactions cost no fee, and its deposits go into its own account. The attacker pays for every attempt,
and pays it to the owner. Three consequences follow.

**Extortion is not credible.** A threat of the form "pay me or I freeze you" costs the attacker the freeze if it is
carried out, and pays the victim. An attacker who gains nothing from the freeze itself would not carry it out, so a
rational owner ignores the threat.

**A long freeze needs a large outside prize.** Denying the owner for a time `T` is worth doing only if the attacker
gains more than the table below from the owner not acting. A day costs about 86 SOL; a week tens of thousands.

**Short freezes are the real exposure.** At the standard tier, with no attacker stake and the cheaper route each
attempt:

| Freeze | Attempts | Cost to the attacker, tip 0.0001 SOL | Tip 0.01 SOL |
|---|---|---|---|
| 10 minutes | 9 | 0.07 SOL | 0.14 SOL |
| 1 hour | 57 | 0.46 SOL | 0.84 SOL |
| 6 hours | 342 | 3.5 SOL | 6.4 SOL |
| 1 day | 1,367 | 86 SOL | 113 SOL |

So an owner whose position needs an action within the hour (collateral before a liquidation, a bid before an
auction closes) can be held off for less than a SOL. That is the case to design around. Keep such positions with
margin measured in days, not minutes, or keep a session key (`SessionGrant`, or `SessionGrantFalcon` for a
post-quantum one), which moves lamports in a single transaction with no window and so cannot be frozen this way. The
attacker's cost goes to the owner in every case, so a frozen hour still leaves the owner richer than before it.

## Bribe markets across leaders (A5)

The bribe column assumed each leader is paid separately. A market can do better for the attacker in convenience: one
contract that pays every leader who leaves the owner's commitment out, paid only if the whole window passes without
it, so the attacker risks nothing on a failed attempt. It cannot do better in price, because a market can lower the
cost of arranging bribes but not what each leader gives up by taking one.

**Claim.** Suppose the owner sends its commitment, with tip `t`, to every leader of the window (the client sends to
the current and upcoming leaders, as Solana's transaction forwarding does). A leader not controlled by the attacker
leaves it out only if it is paid at least `t`, because including it would have earned `t`. So any arrangement in
which the window closes without the owner's commitment pays at least `t` to each such leader, and in total at least
`k (1 − σ) t` on average, where `k` is the number of leaders in the window. This holds whatever the market's form:
one payment or many, conditional or not, before or after the slot.

**Why.** Each leader decides about its own slots. Whatever the contract promises, a leader that includes the owner's
transaction gets `t` from the owner, and one that leaves it out gets what the contract pays it; a rational leader
leaves it out only when the second is at least the first. Summing over the leaders the attacker does not control
gives the bound. A conditional contract (pay only if every leader excludes) changes who bears the risk of failure,
not the amount paid on success, and the attacker's cost is counted on success.

**What the claim needs, and where it fails.**
- *The owner reaches every leader.* If the owner's transaction reaches only the first leader, later leaders give up
  nothing by "excluding" a transaction they never saw. The client must send to all leaders of the window: the
  engine sends the same signed bytes through every provider and again every two slots until it confirms, and each
  RPC node also forwards to upcoming leaders. A relayer that drops it acts as one more leader to bribe, which is why the
  wallet uses at least two providers from different operators.
- *Leaders gain nothing else from exclusion.* A leader that is also the attacker's counterparty (say, the liquidator
  in the position the freeze protects) may accept less than `t`. That leader is part of `σ`, the attacker's share,
  for this purpose.
- *The tip is the owner's to raise.* The burn watch raises `t` after a burned attempt. A tip is paid only when the
  commitment is included, so raising it costs the owner nothing on attempts that are censored.

So the bribe column of the table holds against bribe markets with `σ` read as "leaders who would exclude the owner
for less than the tip". Multiple concurrent proposers, which Solana has discussed, would put several leaders on each
slot and multiply `k`; the claim applies unchanged. This is an economic argument from individual rationality, not a
machine-checked theorem.

## Tiers

`cli.mjs init --tier` (and `enroll --tier`) picks the parameters; `standard` is the default.

| Tier | Window | Leaders to bribe per attempt | Deposits | Floor per track under censorship | Extra wait per action | Press to final, devnet |
|---|---|---|---|---|---|---|
| fast | 4 slots | 1 | 0.001 SOL, doubling every 256 attempts, to 1.024 | 517,994 SOL | 1.6 s | 4.75 s |
| standard | 8 slots | 2 | the same | 517,994 SOL | 3.2 s | 6.12 s |
| vault | 16 slots | 4 | 0.01 SOL, doubling every 64 attempts, to 40.96 | about 21.2 million SOL | 6.4 s | not measured |

The last column is the median of seven transfers on devnet on 20 December 2026, from a client about 230 ms from the provider, with the wallet's
subscription and 250 ms poll (`docs/evidence/devnet-latency-2026-12-20/`). A 2-slot window measured 4.24 s: half a
second faster than the fast tier, but one leader's turn then always covers the window, so it is not offered.

Until 13 December the CLI's default window was 4 slots, which a single leader's turn can cover. Parameters are fixed when an
account is registered (a rotation keeps them), so accounts made before then keep their window; a new account picks
its tier.

## What this does not cover

- A colluding set of leaders that controls every slot for weeks. That is a failure of the chain's liveness, which
  every authenticator on the chain shares. FR-CCR's own guard turns it into a delay with a price, not a theft.
- Leaders who gain from the freeze itself, beyond any bribe. They count in `σ` (above). A full equilibrium with
  such leaders competing in a market is not modelled; Fox, Pai and Resnick (AFT 2023) treat the general setting.
- The leader schedule is stake-weighted and fixed per epoch, so `σ` is the attacker's share of leader slots, not an
  independent draw per window. Over many windows the average is what matters for cost.

## Sources

- T. Dryja, "Post-Quantum commit / reveal Fawkescoin variant as a soft fork", bitcoindev, May 2025,
  https://groups.google.com/g/bitcoindev/c/LpWOcXMcvk8, and replies.
- E. Fox, M. Pai, M. Resnick, "Censorship Resistance in On-Chain Auctions", AFT 2023, arXiv 2301.13321.
- The paper, Theorem `thm:freeze`; `proofs/isabelle/next/Liveness.thy` (`deposit_closed_form`, `freezing_cost`,
  `freezing_time`).
