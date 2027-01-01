# Quantum-strict release

Status: built 31 December 2026 in the Rust wallet core, the Rust engine, the JavaScript and WebAssembly wallets and both program builds
(Anchor and Pinocchio, sharing one rule in `frccr_core::finality`). Deployed on devnet on 1 January 2027 (verifiable
build `12af4797...` from the source published on 1 January 2027, through the upgrader). Tested on a local validator with
`scripts/strict-test.sh`: 7 wallet checks and 6 program checks, passing on each program build and with both the JavaScript and the
WebAssembly wallet (`WALLET=wasm`). Strict release is off by default. Not yet usable on a live cluster: Afterglow's
checkpoint account exists on mainnet and devnet but no checkpoint has reached its quorum yet (read 31 December).

## Why

A reveal releases a one-time secret, and the wallet releases it only once the attempt's close is final (Rule D,
docs/SIMD-0772-FINALITY.md). Solana's finality certificates are BLS signatures. Someone who can forge BLS can show
every provider a finalized view that is not real history, and an honest wallet would then reveal into it.
Quantum-strict adds a second condition that BLS forgery cannot meet.

## The rule

A secret leaves only when, in addition to everything Rule D already requires:

1. every finalized provider reads the vault **and** Afterglow's `Latest` account in one `getMultipleAccounts` call,
   so both come from the same bank;
2. every provider returns identical `Latest` bytes with Afterglow (`Afterg1owgMvi2UpoXsuQUsFYPEXR7MXJQfv3T5B1xGQ`) as
   owner, at the `Latest` PDA (`4CMuo1Av846ucgabiWVtL7Kyub6SGjhfXNz1RoZyfXMk`);
3. it parses (`frccr_core::afterglow::latest_slot`): right length, discriminator and message header, the genesis hash
   every provider agrees on, a non-zero slot that matches the slot inside the signed message;
4. that slot is at or past the close.

Why one snapshot matters: a checkpoint slot past the close says nothing about our commitment on its own. Afterglow's
program accepts a checkpoint only for a `(slot, bank hash)` in the cluster's own SlotHashes, with Falcon-512
signatures from 60% of the epoch's stake. A forged fork cannot carry such a checkpoint past the close, so a bank that
holds both our commitment and that checkpoint is real history up to the checkpoint.

Anything missing, malformed, disagreeing or before the close means wait. Nothing here can make a reveal happen
earlier than Rule D alone would.

## Before the first checkpoint

The wallet never reveals a strict account's secret on the time fallback. The program accepts a reveal after half the
reveal phase without a checkpoint, but that reveal rests on classical finality alone, which is what quantum-strict
exists to avoid. So while no checkpoint is being made, a strict payment cannot complete through the reference wallet.

The wallet therefore starts no attempt it could not release. It commits only while the latest checkpoint is no older
than one reveal phase; otherwise it waits without committing (`'no-checkpoint'` in JavaScript, `NoCheckpoint` in
Rust, error 4 from `wallet_decide_pq`). Without this check each attempt would die at the end of its reveal phase and
the wallet would commit again, paying a fee every time. An attempt already committed stays eligible for release if a
checkpoint arrives.

Nothing is lost while it waits: any wallet can still send the program's fallback reveal and move the funds.

## Cost

- Time: up to one checkpoint interval (64 slots, about 13 s) plus Afterglow's own verification, after classical
  finality. Fits guarded and large actions. Quick pay is unchanged and stays capped.
- Accounts need a reveal phase of at least 192 slots (`STRICT_MIN_DREV`, three checkpoints), or the attempt would
  usually die first. Wallets refuse to turn strict on for a shorter phase, and refuse to decide if parameters read
  from the chain later are too short.
- Each epoch starts with a gap of up to about 30 minutes before Afterglow's stake table holds the new epoch; strict
  actions wait through it.

## What it rests on

- Falcon-512 is unforgeable (a lattice assumption, separate from the hash assumption of the account itself), and
  Afterglow's program is correct. It is unaudited, as FR-CCR is.
- Afterglow's program can be replaced by one ordinary upgrade key today. Whoever holds it could write any `Latest`.
  So quantum-strict removes the BLS assumption from the wallet's release, and adds Afterglow's upgrade key. FR-CCR's
  own program is held through the upgrader by a hash-only account (docs/UPGRADER.md).
- Validators that never register a Falcon key before BLS breaks can be registered by an attacker (an Afterglow limit
  they document).
- Afterglow's upgrade key reaches every account, not only strict ones: the program counts the checkpoint as proof of
  any account's close, so whoever holds that key could also satisfy the on-chain check for ordinary accounts. The
  wallet does not rely on that check for ordinary accounts; it releases on Rule D's finalized views.
- The stakes table can only hold a reveal back. It narrows which votes count and never adds one, so its program can
  delay a reveal to the fallback but never make a false one pass.
- The program does not require the stakes table: a reveal sent without it counts any one final vote, as before.
  Stake weighting holds for reveals the wallet sends, and the wallet's Rule D is what keeps a payment safe.

## Use

- Rust: `wallet.set_quantum_strict(true)?`; the engine reads the snapshot and calls `decide_pq` itself.
- JavaScript: `new Wallet({ ..., quantumStrict: true })`.
- WebAssembly: `core.setStrict(h, true)` and `core.decidePq(h, pqSlot, input)` (Rust `wallet_set_strict`,
  `wallet_decide_pq`); `WasmWallet` reads the snapshot and calls them itself. `wallet_decide` is unchanged.

## On chain

The reveal's finality witnesses may now be of three kinds, classified by each program and judged by one shared function
(`frccr_core::finality::proven`):

| Witness | Counts when |
|---|---|
| Afterglow's `Latest` (owner and address checked) | its slot is at or past the close, for any account |
| A vote account | its `root_slot` is at or past the close, and the account is not strict. If the epoch-stakes table is also passed, only vote accounts it lists count, each once, and together they must hold at least a third of the epoch's stake |
| The epoch-stakes `current` table (`Stakes3chUwJJn6hX3Ts5oBP9nJCjd6HRRLyFa1mzYH`) | never alone: it weighs the vote witnesses. A table for another epoch stops them counting |

Anything else is refused (`NotAVoteAccount`, 6017). A new parameter bit, `SHAPE_STRICT` (0x40 of `a_log2`), marks a
quantum-strict account: only the checkpoint proves the close, the time fallback is half the reveal phase instead of 32
slots, and the reveal phase must be at least 192 slots. It is part of the parameter hash, so it is fixed at
registration. Wallets turn quantum-strict release on by themselves for such an account. The account layout and the
instruction format are unchanged; existing accounts behave as before.

Measured locally, with a wallet forced to reveal right after the close: a strict account's reveal with vote witnesses
only was refused (6018) until 96 slots after the close, and with the checkpoint it landed 2 slots after the close.

The wallets choose with `pqWitnesses` (JavaScript) and `Options::pq_witnesses` (engine), on by default and always on
for a strict account; turn it off for a program older than this release (edgenet, until its upgrade), which refuses
the new kinds. With it on, they pass the checkpoint when it exists, and, when the table holds the current epoch, the table and its largest
vote accounts up to half the stake (at most 24); otherwise the three largest validators, as before.

## On devnet (1 January 2027, `client/test/devnet-witness.mjs`, 4 of 4)

Devnet's Alpenglow roots follow finality closely, so an honest reveal lands inside the 32-slot fallback and the
witnesses are checked. Commit window 8 slots; the stakes table held the current epoch (1248, 23 validators).

| Witnesses | Result |
|---|---|
| the wallet's choice: checkpoint, table, largest validators to half the stake (5 accounts) | accepted 7 slots after the close |
| table and the smallest listed validator (about 0% of stake) | refused (6018) until the fallback; landed 38 slots after the close |
| that validator alone, no table | accepted 5 slots after the close, as before |
| Afterglow's checkpoint alone, still empty on devnet | refused (6018) until the fallback; landed 32 slots after the close |

## Not done

- Edgenet's program is older and has an ordinary upgrade key. It refuses the checkpoint and the stakes table
  (NotAVoteAccount), so on edgenet pass `pqWitnesses: false` until its program is upgraded.
- Mainnet's validator cap. The wallet passes the largest validators up to half the stake, at most 24. Read on
  1 January 2027, mainnet's largest 24 hold 40.0% of the stake and a third needs the largest 17, so a reveal would
  pass only if nearly all of the 24 had voted past the close; otherwise it waits out the fallback. The cap needs
  checking against mainnet, and the transaction size with it, before FR-CCR runs there.
- The epoch boundary. The wallet picks the stakes table by the epoch it reads before sending. A reveal that lands
  just after the epoch turns is checked against last epoch's table, proves nothing by votes, and waits out the
  fallback (or the checkpoint). Rare, and it delays rather than fails.
- A measured end-to-end time on devnet, once Afterglow forms quorums there.
