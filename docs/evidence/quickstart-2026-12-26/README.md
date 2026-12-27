# Quickstart on devnet, 26 December 2026

The two-minute path in [DEVELOPERS.md](../../DEVELOPERS.md), run the way a developer would: the npm package packed at
commit 86dd88f, installed into an empty folder, `examples/js/quickstart.mjs` run against devnet. Program
`678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe`. A second run used the flat tree, to see the other side of the format
choice. Every transaction was read back from the cluster at finalized commitment afterwards.

| account | tree | reveal format | reveal bytes | reveal CU | press to final |
|---|---|---|---|---|---|
| [E5dAHEhW...](https://explorer.solana.com/address/E5dAHEhWZyA39ojvY9fZen9T6CahiVaZzmUxwAdnr4Fr?cluster=devnet) | banded | v0 | 709 | 17,881 | 6.5 s |
| [5ygVWLUk...](https://explorer.solana.com/address/5ygVWLUkCqu1Pm7hyh9dCumsbY76fP1oUYnh6PZqHHb3?cluster=devnet) | flat | v1 | 1,439 | 26,480 | 6.7 s |

What it shows:
- With `txVersion` left at its default, a reveal goes as an ordinary v0 transaction when it fits 1,232 bytes and as
  v1 when it does not. The banded first reveal fits; the flat one, with its longer path, does not.
- Every other transaction (register, fund, commit) is v0 in both runs, so a banded payment never needs v1.
- "Press to final" is the quickstart's own clock, from the start of the payment to the account being final. One run
  each, so read the times as a single sample, not a median. The flat run waited for its window's close to be final
  before revealing (the `waiting` step); the banded one did not need to.
- A reveal is sized before it is signed. `size-check.mjs` builds v0 and v1 transactions at three payload sizes and
  compares the unsigned size with the signed wire size: they match in all six cases (`size-check.txt`).

Files:
- `quickstart-output.txt`: what the two runs printed.
- `transactions.tsv`: every transaction on both accounts, with format, wire bytes, compute, slot, instruction and full
  signature. The 150-CU transaction in each is the funding transfer.
- `size-check.mjs`, `size-check.txt`: the unsigned against signed size check and its output.
