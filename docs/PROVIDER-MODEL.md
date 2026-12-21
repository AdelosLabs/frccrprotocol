# How much a lying RPC provider can do, in numbers

The theorem carries a term `ε_rpc` for "every provider a device uses misreports finality". This note
gives it a model, says what a lie can achieve against each layer of defence, and recommends settings.

## What a lie buys

Rule D releases an attempt's secret only when every configured provider returns the same finalized account bytes,
showing the window closed with the wallet's digest in it. A provider that fabricates such a view (all of them, byte
for byte, when there are several) can make the wallet reveal early. What happens next depends on when:

| When the wallet reveals | What the program does | What the leaked secret allows |
|---|---|---|
| While the window is still open | Refuses (`NotRevealPhase`) | Another commitment in a free place of this window, opened later by the attacker: a forgery |
| After the close, before the close is final, within 32 slots | Refuses unless vote-account roots prove the close final (`FinalityNotProven`) | Nothing in this attempt (no new commitment after the close), unless the close itself is rolled back |
| After the close, and later | Accepts | Nothing: this is the honest case |

So the only forgery a lie enables is through a free place in a window that is still open, and the only thing that
reaches past the program's guard is a rollback of a finalized slot, which is `ε_fin`, not `ε_rpc`.

## Three layers

1. **Several providers (Rule D, E5).** All must agree on identical bytes. With `n` providers that misreport
   independently with probability `p` each, and a common-mode probability `ρ` that they misreport together (one
   backend resold under several names, or one client-software bug), `ε_rpc ≤ ρ + p^n`.
2. **The program's guard.** Covers the second row above; leaves the first.
3. **Seal (opt-in, 13 December).** A wallet that opens a window fills its other `M − 1` places in the same
   transaction (`seal: true`; e2e S20). A leaked secret then has no place to go: the first row stops being a forgery
   and becomes a wasted attempt. To defeat it the adversary must also keep the sealing transaction out, which is
   sent through every provider (E5), and a sealed transaction is all or nothing.

Sealing applies only when the wallet opens the window. If someone else opened it first, the wallet joins as before
and the first row is the residual risk for that attempt; an adversary that opens windows to avoid seals pays `M`
deposits for each (E1).

With sealing, a lying provider can at worst burn the attempt it lied about, which is the liveness cost the freeze
analysis already prices.

## Illustrative numbers

Take a pessimistic `p = 10^-3` per reveal for a single provider (a fabricated finalized view, not an outage) and
`ρ = 10^-5` for a shared failure.

| Setting | `ε_rpc` per reveal |
|---|---|
| One provider | `10^-3` |
| Two independent providers | `10^-6 + 10^-5 ≈ 1.1 × 10^-5` |
| Three independent providers | `≈ 10^-5`: the common mode dominates |
| Any of these, with seal | A forgery also needs the sealing transaction censored by every provider and leader in the window; the residue is the attempt lost |

The numbers are assumptions, not measurements: there is no public record of RPC providers fabricating finalized
state. Their use is the shape. After two providers, adding a third buys little; what lowers `ρ` is diversity.

## Recommendations

- Use at least two providers run by different operators, on different validator clients where possible (Agave and
  Firedancer), so a single bug is not common mode. The CLI already warns with one.
- Turn on seal for accounts that hold value. It costs nothing net (deposits go to the owner's account) beyond holding
  `(2M − 1) · d(j)` during one action, 0.015 SOL at the standard tier, and it gives up the window's other places,
  which only the owner's other devices would have used.
- A reveal refused with `NotRevealPhase` means a provider lied. A wallet should drop that provider set and tell the
  owner; the burn watch reports the lost attempt.

## What stays open

A measured `p` and `ρ` (an audit of real providers' finalized answers against a validator one runs), and stating the
seal in the model, which would let the theorem replace `ε_rpc` by a censorship term for sealed accounts.

The audit for `p` runs from 13 December 2026: `tools/rpc-audit/audit.mjs` checks, every 20 seconds and for each
provider, that its finalized slot never goes back, that the `Clock` it returns at finalized matches the slot it claims,
that a finalized block is the same at every provider, and that it is unchanged an hour later.
`tools/rpc-audit/report.mjs` turns the log into a bound: with no wrong answer in `N` checks, `p < 3/N` at 95%. It
started with one provider (Helius, mainnet), which bounds that provider's own inconsistencies; cross-provider checks
start when a second operator is added. No comparison between providers can see a lie they all tell together, so `ρ`
still needs a node of our own, or providers on different validator clients.
