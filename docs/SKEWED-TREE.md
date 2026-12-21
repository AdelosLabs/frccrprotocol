# The banded attempt tree (suite v2, shape 1)

Status: built, machine-checked and measured (`proofs/isabelle/banded`, `docs/BENCHMARKS.md`). Shape 0 (the flat tree)
stays valid for every account registered with it.

## Why

Almost every action succeeds at attempt 0. In the flat tree every attempt, including attempt 0, carries a 16-node
path: 768 bytes and about 8,000 compute units of the reveal. The banded tree keeps all 2^n attempts and the same
hash, but puts early attempts near the root, so attempt 0 carries one node (48 bytes). Late attempts get longer
paths; they only happen under attack, and every one of them has already cost the attacker escalating deposits.

## Shape

`n = a_log2`. Attempts are grouped into bands. Band `b`, for `b` in `0..n`, holds the `2^b` attempts
`j` in `[2^b - 1, 2^(b+1) - 1)`, so band 0 is attempt 0, band 1 is attempts 1 and 2, and so on. Bands 0 to n-1 hold
`2^n - 1` attempts. The last attempt, `j = 2^n - 1`, is the tail.

```
          S_0
         /   \
      T_0     S_1
             /   \
          T_1     S_2
                 /   \
              T_2     ...
                         \
                          S_n = leaf(2^n - 1)   (the tail)
```

- `T_b` is the root of a complete binary tree of height `b` over band `b`'s leaves, in order of `j`.
- `S_b = spine(b, T_b, S_(b+1))` for `b < n`, and `S_n` is the tail's leaf. The cell's root is `S_0`.

## Hashes

All three use the suite's 384-bit `H` with distinct tags, and every input that names a position has a fixed width.
The cell prefix is the same 45 bytes as the flat tree (label, epoch, track, cell index).

| node | input |
|---|---|
| leaf (unchanged) | `TAG_LEAF`, cell, `j` (u32 LE), head |
| band node | `TAG_BNODE`, cell, `b` (u8), level (u8), index within the band at that level (u32 LE), left, right |
| spine node | `TAG_SPINE`, cell, `b` (u8), `T_b`, `S_(b+1)` |

The leaf binds `j` globally, and every inner node binds its position, so a node cannot be replayed at another band,
level, index or spine depth. `TAG_BNODE` and `TAG_SPINE` are new tags, distinct from the flat tree's `TAG_NODE`, so a
flat node can never stand in for a banded one.

## Path

For `j < 2^n - 1` in band `b = floor(log2(j + 1))`, with in-band index `k = j - (2^b - 1)`, the path is, in order:

1. the `b` siblings inside band `b`'s tree, leaves first (the flat tree's rule applied to `k`);
2. `S_(b+1)`;
3. `T_(b-1)`, `T_(b-2)`, ..., `T_0`.

Its length is `2b + 1`. For the tail the path is `T_(n-1)`, ..., `T_0`, length `n`.

The verifier computes the expected length from `j` alone and rejects any other length before hashing. Lengths at
`n = 16`: attempt 0 has 1 node, attempts 1 and 2 have 3, attempts 3 to 6 have 5, and the longest (band 15) has 31,
which is 1,488 bytes and still fits a v1 transaction.

## Where the shape lives

The parameter byte `a_log2` carries the shape in its top bit: `a_log2 = n | 0x80` is the banded tree with `2^n`
attempts. The byte is already inside the parameter hash, so the shape is bound to the account at registration and can
never change for it. Accounts registered with a plain `n` keep the flat tree. Old program builds reject the new byte
(their check is `1 <= a_log2 <= 20`), so they fail closed on banded accounts.

## Security

The binding argument is the flat tree's: two different (`j`, head, path) triples that reach the same root give an `H`
collision at the first node where they differ, because every node's input fixes its position. Nothing about the
attempt count, the deposits, the windows or the recovery track changes. The one new observable is the path length,
which reveals the band of `j`; `j` is already public in the reveal.

Proof work: the Merkle binding lemma is restated for a tree of fixed public shape with position-labelled nodes
(Isabelle `Find_Set`, EasyCrypt Merkle module), with a broken twin where the spine node omits `b`.

## Expected cost (to be measured)

Attempt 0: reveal about 735 bytes and about 5,500 compute units in the Pinocchio build, against 1,471 bytes and
12,402. The wallet's work to build a cell is unchanged (about `2^(n+1)` hashes).
