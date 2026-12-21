# Several devices, one key

A device holds the key and the request it is trying to execute, and nothing else (paper, Section 4.3). This note
states what that buys, how each part is checked, and the one rule a wallet built on FR-CCR must follow.

## The theorem

For one account, any number of devices sharing its key, any requests, crashes and retries, and an adversary who
controls the network:

1. **Safety.** Every executed action was requested by a device, with the identifier it was requested with.
   Checked: Theorem 1 in Isabelle (quantum, with probabilities), and `no_forgery` in Tamarin.
2. **At most once.** A request identifier executes at most once while it is among the last 32 executed. Exactly: a
   non-zero identifier that executes twice has at least 32 other non-zero executions strictly between the two.
   Checked: `at_most_once` in Tamarin (unbounded log), `repeat_needs_n_between` in Isabelle (the 32-slot ring).
   Without the log, or with the identifier outside the commitment, Tamarin finds the double execution.
3. **Collisions cost time, not attempts.** When several devices commit in one attempt, one request executes and the
   others commit again in the next cell. Execution moves the account to the next cell and sets the attempt counter to
   zero (`programs/frccr/src/lib.rs`, the effects after `Authorized`), so collisions never use up attempts; only
   unopened windows do. With `n` requests in flight, the last one executes within `n` windows of the first, under the
   liveness assumptions of Theorem 2. Checked: `collision_both_execute` in Tamarin shows both execute; the rest is
   that reading of the program.

## The rule for wallets

**Make the request identifier once, when the user decides, and keep it with the request until the finalized view
shows it executed.** A device that crashes and starts again must reuse it. A new identifier is a new request: if the
first one had already executed, the second executes too, exactly as resending a payment in any wallet would.

- The CLI prints the identifier before it commits and takes `--request-id` to resume a stopped run.
- The wallet core (`frccr-wallet`, `decide`) stops when the finalized view holds the identifier, and waits while only
  the latest view does (Rule D2).
- Identifier zero opts out of the log. Use it only for actions that are safe to repeat.
- A retry after 32 other executions is not caught by the program. A wallet that may sit on a request that long
  should check its own history first.
