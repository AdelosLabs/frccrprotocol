# Would a 256-bit hash be worth it?

FR-CCR's `H` gives 384 bits from two Keccak-256 syscalls. One syscall would give 256 bits. This note answers what that "economy suite" would save, what it would cost, and whether to offer it.

## What it would save

Hashing is most of a reveal (docs/BENCHMARKS.md, Pinocchio build): about 8,000 CU for the Merkle path, 930 for the
commitment, 520 for the head and 490 for the parameters and context, out of 12,402. Halving the syscalls would take
roughly 4,500 to 5,000 CU off a reveal, so an action would cost about 9,500 CU instead of 14,243. That figure is an
estimate from the breakdown, not a measurement.

Bytes shrink too: 17 path entries and the secret and head go from 48 to 32 bytes, about 300 bytes in all. A reveal
would be about 1,100 bytes and fit a v0 transaction (1,232 bytes), so wallets that cannot build v1 transactions
could submit it.

## What it would cost

The bound. At `λ = 256` with the paper's sizing (`Q = 2^80` evaluations over the system's life, honest ones
included), the Merkle term `c (Q+1)^3 / 2^λ` is about `2^-16`, and the head and commitment terms are about `2^-25` and
`2^-22` (paper, Figure "Terms of Theorem 1"). These are not loose proof artefacts. Quantum collision search (Brassard,
Høyer and Tapp) succeeds with probability about `Q^3 / 2^λ` with `Q` queries, so in the query model the Merkle term is
tight: an adversary allowed `2^80` queries really does find a 256-bit collision with probability about `2^-16`.

What protects a 256-bit suite in practice is physics, not the theorem. The collision algorithm that achieves `Q^3/N`
needs quantum random-access memory of about `2^85` entries, and the classical route costs about `2^128` hash
evaluations (docs/PHYSICAL-COST.md puts a SHA3-256-level collision at about 400 years of today's world energy). That
is a real argument, but it is an estimate about hardware, and the claim FR-CCR makes is a proved bound.

## Decision

No economy suite. FR-CCR keeps `λ = 384`, the only setting at which every term of the proved bound is below `2^-140`.
A 256-bit variant could only be offered with its own, weaker theorem and a physical-cost argument beside it, and the
saving (about a third of an action's compute, which is already a thirty-fifth of SLH-DSA's) does not justify two
security claims. If compute ever matters more than the bound, the cheaper lever is a wider Merkle tree (fewer, larger
nodes per path), which keeps `λ = 384`.
