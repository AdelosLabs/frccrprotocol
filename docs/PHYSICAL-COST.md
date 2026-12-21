# What the generic attacks cost in hardware, time and energy

The security theorem bounds an attacker's success after a number of hash queries (2^80 in the concrete numbers). It
does not say what those queries cost to run. This note does, for the generic attacks on FR-CCR's hash `H`
(384-bit output, two Keccak-256 calls) and on its keys, under the limits a real quantum computer works within.
13 December 2026.

## Method

A Grover search over a space of size `N`, on machines that may each run for at most a depth `D`, has to split the
space: each machine runs `t = D / d` iterations, where `d` is one iteration's depth, so it covers `t^2` points, and
`N / t^2` machines are needed. Total cost is machines times width times depth (logical-qubit-cycles). Splitting the
space loses Grover's square-root gain on the split part (Zalka 1999), which is why depth limits matter. This
accounting, `m ≥ (S τ / D)^2` machines for `S` iterations of depth `τ` under a cap `D`, is machine-checked in Lean by
Karagiannis (arXiv 2611.41529, November 2026); his SHA-256 table (2^179.6 machines at a 2^64-cycle cap, from Amy et
al.'s figures) is reproduced exactly by ours.

Inputs:

- One `H` evaluation: Amy et al. (SAC 2016, ePrint 2016/992) estimate one SHA3-256 Grover iteration at about
  2^18.5 surface-code cycles of depth and 2^20 logical qubits (2^146.5 cycles and 2^20 qubits over 2^128
  iterations). `H` runs two Keccak calls side by side, and our inputs span two Keccak blocks, so we take 2^19.5 and
  2^21.
- One SHA-512 compression: about 2^26 cycles and 2^13 qubits, our estimate scaled from their SHA-256 figure
  (2^25.8 cycles per iteration). One BIP39 seed computation (PBKDF2-HMAC-SHA512, 2,048 rounds, two compressions
  each, in sequence): about 2^39 cycles. These two are rougher than the Keccak figure: we found no published Grover
  circuit for SHA-512 or PBKDF2 (searched 13 December 2026).
- Depth budgets: NIST's MAXDEPTH values, 2^40, 2^64 and 2^96 logical gates (a year of envisioned quantum hardware,
  a decade of classical hardware, a millennium of atomic-scale qubits at light-speed propagation), and a physical
  one: ten years at one microsecond per surface-code cycle, about 2^48 cycles.
- Units. The ten-year column is in surface-code cycles throughout and is the one to quote. The NIST columns apply
  MAXDEPTH as a cap on cycles, but NIST counts logical gates, and a logical gate takes many cycles (on the order of
  the code distance, say 25). A cycle cap is therefore stricter than NIST's, and those columns understate what an
  attacker with NIST's budget can do: with `c` cycles per gate, divide their machine counts by `c^2`.

## Quantum search (Grover with a depth limit)

| Target | Search space | Ten years at 1 µs per cycle | NIST MAXDEPTH 2^64 | NIST MAXDEPTH 2^96 |
|---|---|---|---|---|
| Forge one head, leaf, node or opening (preimage of `H`) | 2^384 | 2^327 machines | 2^295 machines | 2^231 machines |
| The same, against 2^64 targets at once | 2^320 | 2^263 machines | 2^231 machines | 2^167 machines |
| A fresh 64-byte owner key, from its public label | 2^512 | 2^455 machines | 2^423 machines | 2^359 machines |
| A key from a raw 32-byte wallet seed (Shor yields the Ed25519 scalar, which is SHA-512 of the seed) | 2^256 | 2^212 machines | 2^180 machines | 2^116 machines |
| A key from a 12-word mnemonic (BIP39 in the oracle) | 2^128 | 2^110 machines | 2^78 machines | **2^14 machines** |
| For scale: a SHA3-256 preimage (Amy et al.) | 2^256 | 2^197 machines | 2^165 machines | 2^101 machines |

NIST's Category 5 (key search on AES-256) costs about 2^298 / MAXDEPTH quantum gates, 2^234 at MAXDEPTH 2^64. Every
FR-CCR row except the mnemonic one sits far above it.

**The one row to act on.** A 12-word mnemonic holds 128 bits. Under NIST's most extreme assumption (2^96 gates of
depth, a millennium of atomic-scale hardware) about 16,000 machines would recover it if the cap counted cycles, and,
at 25 cycles per logical gate, a few dozen machines under NIST's own gate count. Nothing physical today comes
near that, but it is the only target in the table that is not absurd under some stated assumption. Wallets that
derive FR-CCR keys from a seed phrase should ask for 24 words (256 bits: 2^142 machines at the same budget, about
2^133 at 25 cycles per gate), and fresh random 64-byte keys remain the default. An account enrolled from a 12-word
wallet should rotate to fresh random keys once enrolled (`cli.mjs rotate --wallet`): after that its keys no longer
come from the phrase at all. Stretching the seed derivation helps less than it seems, because BIP39's own 2,048
rounds already make each guess about 2^39 cycles deep; a stretch must be far deeper than that to matter.

## Collisions, and the energy floor

The best collision search on a 384-bit output costs about 2^192 evaluations. Quantum algorithms do not help in
practice: Brassard, Høyer and Tapp need 2^128 queries but also 2^128 qubits of quantum-accessible memory, and
Bernstein (2009) shows that, counting hardware, they do no better than classical parallel search. NIST prices a
SHA3-384 collision at 2^210 classical gates and uses it to define Category 4; `H`'s generic collision resistance is
that of a 384-bit hash, so FR-CCR's collision term sits at Category 4.

Energy gives an independent floor. An irreversible computation spends at least kT ln 2 per erased bit (Landauer).
At one erased bit per gate, 2^210 gates cost about 4.7 × 10^42 J at room temperature: 3.9% of everything the Sun will
radiate in its ten-billion-year life. At 3 K, the temperature of deep space, it is still 0.04%. For comparison, a
SHA3-256-level collision (2^146 gates) costs about 2.6 × 10^23 J, about 400 years of today's world energy use.
Reversible computing can in principle go below the Landauer cost; no one has built it at scale.

## What this adds to the theorem

The theorem's weakest concrete term is the one for seed-derived keys (about 2^-64 at 2^80 queries and 2^30 accounts,
since Key_Mult.thy handles all accounts in one step; it was 2^-34 one account at a time). That weakness
comes from counting queries with no cost attached. Once each query has to run on hardware with a depth limit, the
same keys need 2^212 machines (raw seed) or 2^110 machines (12-word mnemonic) for a ten-year attack. The
query-count bound and this table answer different questions: the first is proved, the second is an estimate whose
inputs are cited above, and both should be quoted together.

## Sources

- M. Amy, O. Di Matteo, V. Gheorghiu, M. Mosca, A. Parent, J. Schanck. Estimating the cost of generic quantum
  pre-image attacks on SHA-2 and SHA-3. SAC 2016; ePrint 2016/992.
- NIST. Post-quantum cryptography, security (evaluation criteria), section 4.A.5 (MAXDEPTH and category gate counts),
  read 13 December 2026.
- C. Zalka. Grover's quantum searching algorithm is optimal. Physical Review A 60, 1999 (parallel search).
- K. Karagiannis. Machine-checked depth-constrained costs for Grover attacks on AES and SHA-2. arXiv 2611.41529,
  November 2026.
- G. Brassard, P. Høyer, A. Tapp. Quantum cryptanalysis of hash and claw-free functions. LATIN 1998.
- D. J. Bernstein. Cost analysis of hash collisions: will quantum computers make SHARCS obsolete? SHARCS 2009.
- R. Landauer. Irreversibility and heat generation in the computing process. IBM Journal 5, 1961.
