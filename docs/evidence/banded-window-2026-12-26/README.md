# Banded tree and a 2-slot window, edgenet, 26 December 2026

The program is the verifiable build of commit afbef9f on edgenet (`678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe`).
Three fresh accounts at 2^16 attempts, seven lamport transfers each through `client/test/timeline.mjs` (250 ms poll,
ed25519 payer, v1 transactions). Every account's stored parameters and every transaction were read back from the
cluster afterwards (edgenet returns no program logs, so instructions were told apart by their discriminators).

| account | tree | window | reveal CU (median) | reveal bytes | commits for 7 payments | press to final (median) |
|---|---|---|---|---|---|---|
| 5fkijhQB... | flat | 4 slots | 26,483 | 1,471 | 7 | 2.97 s |
| FNKaiZGD... | banded | 4 slots | 17,884 | 751 | 7 | 3.05 s |
| DknBr68k... | banded | 2 slots | 17,884 | 751 | 7 | 2.57 s |

What it shows:
- The banded tree is a cost and size win, not a latency one: a third less compute and half the bytes in each reveal,
  the same time to final. It lets more payments fit in a block and in a packed relayer transaction.
- The 2-slot window takes about 0.43 s off the wait between commit and reveal (1.23 s against 1.66 s). No attempt was
  lost: seven commits for seven payments. Edgenet is quiet, so this says nothing yet about a congested cluster, where a
  commit that misses a 2-slot window costs an attempt and its deposit. The window bound in the paper has not been
  re-checked for 2 slots.
- Trade-off: a banded account's longest path is 31 nodes (1,488 bytes) against 16 (768). Swaps reserve room for the
  longest reveal, so the largest routes get about 720 bytes less space.

## Devnet, the same day (paid Helius endpoint, about 230 ms away)

| account | tree | window | reveal CU (median) | reveal bytes | commits for 7 payments | press to final (median) |
|---|---|---|---|---|---|---|
| E5z6EWC5... | flat | 4 slots | 26,483 | 1,471 | 7 | 4.89 s |
| 9wBu4wCD... | banded | 4 slots | 17,884 | 751 | 7 | 4.75 s |
| 8jU1FgZj... | banded | 2 slots | 17,884 | 751 | 7 | 4.79 s |

Sample reveals: flat 4D41AU1m26y4cSGkLKYjmWFhzfYBRtDPJ6z7cf7V6vkbJGUMtrBGvqqzjLi8oAm7UcrirDz5u1psrkg4PV9BmJPo, banded
4DNNiuPW7uq8yMP7hyAzcQFsEiSxJYpM4zYdXi4ssiCShwY46fsghSUf47gfatHyJHZqbpVQb6BbDz1WrkETuQjk.

On devnet the 2-slot window took 0.3 s off the commit-to-reveal wait (2.01 s against 2.33 s) but nothing off the total:
the time for the commit to land (about 1.8 to 1.9 s from this machine) dominates. The window is not worth its risk here.

Not yet done: a run under load.

Logs: `edgenet-flat-dcom4.log`, `edgenet-banded-dcom4.log`, `edgenet-banded-dcom2.log`.
