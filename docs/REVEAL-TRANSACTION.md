# What the commitment covers in a reveal transaction, and what it does not

A Vector signature covers the whole transaction it sits in. An FR-CCR commitment covers the action: its kind, every
account and byte of a call, the amounts, the request identifier and the next root. Whoever submits the reveal chooses
the rest of the transaction. This note lists what that lets a submitter do, checked against the program
(`programs/frccr`, and `programs/frccr-fast`, which has the same checks).

## What the submitter chooses

- The fee payer, and so who pays the fees and the commit deposit.
- The compute-unit limit, the loaded-data limit and the priority fee.
- Every other instruction in the transaction, before and after the reveal, and their order.
- The finality-witness accounts.
- The recipient of a `Tip`. Only its amount is committed; paying whoever relays is the point of a tip.

## What the submitter cannot change

- Anything in the action. A changed byte opens no eligible digest (`NotCommitted`).
- A transfer's destination (checked against the committed key, `AccountsMismatch`), or a call's program, accounts,
  flags and data.
- Who signs a call: the account's address is the only signer FR-CCR provides, and only where the action says so.
- The account's state, except through this program's own instructions, each of which checks the phase.

## What follows

**1. A submitter can make a reveal fail, and the secret is then public.** A compute limit set too low, or a failing
instruction placed before the reveal, aborts the transaction after the secret has been broadcast. That is not a
safety problem: the window closed before the reveal phase began, so no new digest can be committed for this
attempt (`WindowClosed`), and the secret opens only what was already committed, which is the owner's own action
(and junk that opens to nothing). Anyone holding the secret can only replay the owner's request. It is a liveness
problem of the same kind as censorship: the owner resubmits through another submitter during the reveal phase
(150 slots), and if every submitter refuses, the attempt dies and the next one is used. **Wallet rule:** submit
reveals with the wallet's own payer, or through several relayers at once.

**2. A submitter can wrap a call atomically.** Instructions placed around a reveal run in the same transaction, so a
submitter can move a price a call depends on and move it back, with no risk to itself. Any public transaction can be
sandwiched by a leader; a relayer makes it atomic. **Integrator rule:** a price-sensitive call carries its own bounds
(minimum out, deadline) inside its instruction data. The commitment binds the data, so the bounds hold.

**3. A target program must not read the account's intent from sibling instructions.** The account's signature on a
call covers that call only. A program that inspects the instructions sysvar and treats a signer's presence as
consent to the transaction around it (a repayment that must follow, a verification that must precede) would accept
instructions the owner never committed to. **Integrator rule:** treat the FR-CCR account as having approved exactly
the one committed call.

**4. The account is writable for the whole transaction, but only this program can write it.** Other instructions can
add lamports to it, never remove them. A sibling `commit` placed after the reveal opens the next cell's window early;
anyone can do that at any time, it costs them a deposit paid to the account, and it is the junk case the security
bound already counts. A sibling `commit` before the reveal is refused (`WindowClosed`).

## If an owner wants the whole transaction covered

The `solo` action kind (tag 9, added 13 December) wraps any top-level action and executes it only when the reveal is
alone in its transaction: every other instruction must belong to the compute budget program, and the reveal itself
must appear once. The program reads this from the instructions sysvar, which the wallet passes as the action's last
account (`frccr_core::solo_ok`, the same function in both builds). That closes cases 2 and 3 for owners who choose it.
The price is that a solo action cannot share its transaction: no batching with other programs' instructions, and no
pipelined commit for the next request (both wallets skip it). A relayer can still starve or drop a solo reveal (case
1), which the burn watch and sending through several providers answer. Existing encodings are unchanged: tag 9 was
unused, so every action that decoded before decodes to the same thing. Tested in e2e S19 on both builds: a memo or a
commitment beside a solo reveal is refused (`NotAlone`, 6024), and alone it executes.
