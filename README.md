# FR-CCR

**A Solana account a quantum computer can't take.**

![FR-CCR: commit, wait for finality, reveal. Measured compute, bytes and time for each step, and what an attack costs](images/frccr-card.png)

FR-CCR (freeze-resistant commit, close, reveal) is a Solana program that authorizes every action on an account with
hash functions alone. There is no ed25519 key and no lattice key behind the account: the owner commits to an action,
waits for the commitment to be final, then reveals a one-time secret that opens only that action. Codename HALF, Hash
Authorization by Ledger Finality.

> Prototype. Not audited. Devnet program `678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe` (also on edgenet).

**Start here:** [CLI](#cli-quick-start) · [SDK](#sdk) · [use it from your program](docs/INTEGRATE.md) ·
[whitepaper](whitepaper/frccr-whitepaper.pdf) · [proofs and evidence](#proofs-and-evidence) · [measurements](#measured)

| | |
|---|---|
| Root key | Keccak-256 only: one-time credentials in a 2^16-leaf Merkle tree per cell, 384-bit values |
| A payment | Two small transactions, 8,114 compute units together (Pinocchio build, banded tree); final in about 6 s on devnet |
| Fee payer | Anyone. The owner never signs the transaction, so a relayer or app can pay, including a post-quantum one |
| Under censorship | A leaked secret is retired; every burned attempt costs the attacker a deposit paid to the account |
| Lost key | A recovery claim that completes after about 7 days unless the owner acts |
| Wallet state | None. Any device holding the key rebuilds everything from the chain |
| Everyday amounts | Optional capped session keys (Winternitz or Falcon-512) with a cap and expiry the program enforces, one transaction |
| Proofs | Tamarin, EasyCrypt, Isabelle/HOL, Lean 4 and Kani, each with a broken twin that must fail |

## CLI quick start

The `frccr` CLI puts a program's upgrade authority behind a hash-only account, upgrades through commit and reveal, and
registers accounts for existing wallets before Q-Day. It needs Node 20+, Rust with the `wasm32-unknown-unknown`
target, and (for `upgrade`) the Solana CLI.

```sh
git clone https://github.com/AdelosLabs/frccrprotocol && cd frccrprotocol
cargo fetch --locked && ./scripts/build-wasm.sh        # the Rust wallet core, as WebAssembly
cd client && npm ci && npm install --global .           # puts `frccr` on your PATH

export FRCCR_RPC=<devnet RPC URL>                       # FRCCR_FINAL_RPCS=<a second provider> to cross-check finality
frccr init --name team                                  # new keys in ~/.frccr, account registered
frccr status --name team
frccr protect <PROGRAM_ID> --name team --yes            # the program's upgrade authority moves to the account
frccr upgrade <PROGRAM_ID> target/deploy/my_program.so --name team    # commit, wait for finality, reveal
```

| Command | What it does |
|---|---|
| `init`, `status` | Create keys (a main key and a recovery key, 64 bytes each) and register the account; show it |
| `protect`, `release` | Hand a program's upgrade authority to the account, or back to a key |
| `upgrade` | Upgrade the program through commit and reveal (`--buffer` resumes) |
| `take`, `give`, `upgrade --upgrader` | The same through the upgrader program, which can also upgrade FR-CCR itself |
| `enroll` | Before Q-Day: register an FR-CCR account keyed by an existing wallet's seed and record that wallet's address against it, once |
| `rotate` | Replace the account's keys with fresh ones; same account, new epoch |

Every command takes `--request-id` to resume: a request never executes twice. `--tier fast|standard|vault` picks the
deposit schedule ([docs/FREEZE-ECONOMICS.md](docs/FREEZE-ECONOMICS.md)). Move the recovery key offline after `init`.

## SDK

**JavaScript** (`client/`, built on `@solana/kit`). The wallet is the Rust core compiled to WebAssembly; the account is a
PDA of the FR-CCR program, made by `frccr init` or `F.ixRegister`.

```js
import { sha256 } from '@noble/hashes/sha2';
import * as F from './client/frccr.mjs';
import { WasmWallet, loadCore } from './client/wasm-wallet.mjs';

await loadCore();
const params = { a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10,   // the standard tier
                 cluster: sha256(new TextEncoder().encode('solana-devnet')) };
const w = new WasmWallet({ key, params, rpc, finalRpcs: [rpcA, rpcB], payer });   // key: 64 bytes; payer pays fees only
const account = await w.vault();
await w.run({
  requestId: crypto.getRandomValues(new Uint8Array(16)),   // reuse it to resume; it never executes twice
  kind: { type: 'transfer', to: F.addrBytes(recipient), lamports: 1_500_000_000n },
});
```

Actions besides `transfer`: `invoke` (call any program with the account as signer), `batch`, `bound` (revert unless
the balances change as committed), capped session keys, guardians, heir, devices and rotation. The full list is
`encodeKind` in `client/frccr.mjs`; the guard is in [docs/GUARD.md](docs/GUARD.md).

**Rust.** `crates/frccr-core` (byte formats, hashes, trees, canonical actions), `crates/frccr-wallet` (the wallet's
decisions, no I/O) and `crates/frccr-engine` (enrollment, pipelined actions, sessions, rotation, recovery) are the same
code the WebAssembly module and wallet apps run.

**From your own program**, no dependency at all: store the account's PDA as an authority and require it as a signer.
The account signs only for an action its owner committed to. Anchor example: [docs/INTEGRATE.md](docs/INTEGRATE.md).

## How it works

```
 owner                         Solana program                       chain
   |  1. commit H(action, secret) ->  window opens, deposit held  ->  finalized
   |  2. reveal secret + action    ->  checks path, finality, rules  ->  action executes
   |                                   leaked secret is retired; next attempt is fresh
```

1. The wallet commits to exactly what it wants to do, without revealing anything.
2. Once that commitment is final, it reveals a one-time secret. The secret opens only the action already committed.
3. Anyone who sees the secret is too late to change the action. If they block the reveal, the attempt dies, and each
   new attempt costs them a deposit (doubling every 256 attempts) that is paid to the account.

Frozen, not stolen.

## What it rests on

- **Hash functions** for the account's authority (Keccak-256, as Solana exposes it to programs).
- **Solana's finality.** A reveal is only safe once its commitment is final. Today Solana's consensus signatures are
  not post-quantum; when they are, nothing in FR-CCR changes.
  An account can already ask for more. A quantum-strict account ([docs/QUANTUM-STRICT.md](docs/QUANTUM-STRICT.md))
  takes only Blueshift's Afterglow checkpoint, signed with Falcon-512, as proof that a commitment is final. The
  reference wallet reveals only once such a checkpoint covers the close, and starts no payment while none is being
  made. No Afterglow checkpoint has finalized on any cluster yet, so strict payments wait until one does. Nothing is
  lost meanwhile: the program still accepts a reveal after half the reveal phase, so the funds can always be moved by
  a wallet that sends one; the reference wallet does not, because that reveal rests on classical finality alone.
  For other accounts the wallet passes vote accounts, and when it also passes the epoch-stakes table they count by
  stake and must hold at least a third of the epoch's stake. Devnet has run this release since 1 January 2027.
- **A fee payer**, which today is an ordinary ed25519 key that holds only fees. It can never move the account's funds.
  On edgenet the fee payer is already post-quantum: see below.

## Measured

**Devnet** (suite v2 Keccak, production parameters):

| Instruction | Compute units | Transaction bytes |
|---|---|---|
| commit | 10,063 | 307 |
| reveal with finality guard (transfer) | 24,880 | 1,471 (v1 transaction) |
| reveal with finality guard (Memo CPI) | 54,325 | 1,539 |
| register | 14,040 | 447 |

The Pinocchio build (`programs/frccr-fast`) runs the same instructions in 1,841 CU (commit) and 12,402 CU (reveal).
With the banded tree ([docs/SKEWED-TREE.md](docs/SKEWED-TREE.md)) the reveal at the first attempt, the one almost
every action uses, carries a 48-byte path instead of 768 bytes and costs 5,918 CU instead of 12,453 in the same
harness. A request is final about 5.75 s after it is made at the default 8-slot commit window (4.62 s at 4 slots), and a
hash-only quick payment about 1.9 s (21 Dec 2026, `docs/evidence/devnet-2026-12-21`). On edgenet the same sends take
3.43 s and 2.84 s, and a quick payment 0.55 s (`docs/evidence/edgenet-2026-12-21-measure`).

**Edgenet with a post-quantum fee payer** (rerun 24 Dec 2026 on the current build, v2 transactions, ML-DSA-44 typed
signer, nothing signed with ed25519; `docs/evidence/edgenet-2026-12-24`, with the transaction ids):

| | bytes | compute units |
|---|---|---|
| one payment, commit + reveal | 3,988 + 5,141 | 10,650 + 26,482 |
| three accounts, one payer: 3 commits in one transaction | 4,204 | 31,950 |
| three accounts, one payer: 3 reveals in one transaction | 7,471 | 79,446 |

Edgenet was reset after 22 December; its transactions before 24 December no longer resolve. Devnet's still do, and the
24 December runs are the current edgenet evidence. Edgenet's program can be upgraded by the ordinary key that deployed
it; devnet's only through the upgrader ([docs/GUARD.md](docs/GUARD.md), section 8).

With the ML-DSA-44 payer a payment was final 3.8 to 4.6 s after it was made (24 Dec). With one payer signature shared across accounts a payment costs about
3.9 kB, the same as a native ML-DSA-44 transfer, while the account itself rests on hashes only. Throughput under
full-block load has not been measured yet; until it is, any TPS figure for FR-CCR is arithmetic.

More: [docs/BENCHMARKS.md](docs/BENCHMARKS.md).

## Proofs and evidence

![The full audit wall passing: lint, tests, the Falcon verifier against fn-dsa and FIPS 202, semgrep, dependencies and secrets](proofs/evidence/shots-2026-12-14/audit.png)

- [proofs/PAPER-MAP.md](proofs/PAPER-MAP.md) maps each claim to the file that checks it. [SOUNDNESS.md](SOUNDNESS.md)
  says what each check covers and where it stops.
- `docs/evidence/` holds dated runs on devnet and edgenet: transaction signatures, timings and screenshots, including
  the reference wallet built on FR-CCR (codename Tern).
- The devnet program rebuilds to the same hash from source: [docs/VERIFY.md](docs/VERIFY.md).

## Layout

| Path | What |
|---|---|
| `crates/frccr-core` | Byte formats and hashes, Merkle trees, canonical actions. Shared by the programs and tooling |
| `programs/frccr` | The Anchor program: register, commit, reveal, poke; attempts, deposits, recovery, duplicate guard |
| `programs/frccr-fast` | The same program in Pinocchio: same address, encoding, layout, checks and errors, 59% less compute |
| `programs/upgrader` | Puts a program's upgrade authority under an FR-CCR account |
| `crates/frccr-wallet` | The stateless wallet's decision logic (Rules D and D2), no I/O, native and WebAssembly |
| `crates/frccr-engine` | A Rust engine for wallet apps: enrollment, pipelined actions, sessions, rotation, recovery, migration |
| `crates/frccr-falcon`, `crates/frccr-fnvrfy` | Falcon-512 session keys and the on-chain verifier (about 210,000 CU) |
| `crates/frccr-wasm` | The wallet core as a 222 KB WebAssembly module |
| `crates/frccr-kani` | Kani harnesses for the decoder, the projection and the Falcon verifier |
| `client/` | An independent TypeScript implementation and CLI, a JS wallet, and the end-to-end tests |
| `proofs/` | Isabelle, EasyCrypt and Tamarin; `proofs/PAPER-MAP.md` maps each claim to its file |
| `vectors/` | Shared test vectors for every implementation |
| `tools/` | The audit wall, an audit of RPC providers' finality answers, and the load generator (`tools/loadtest`) |

## Running it

```sh
cargo test --workspace --exclude frccr-wasm
./scripts/build-wasm.sh
cd client && npm ci
node test/vectors.mjs           # the JS wallet against the shared vectors
node test/falcon-vectors.mjs    # the WebAssembly wallet against the Falcon vectors
node test/wasm-parity.mjs       # the WebAssembly core and JS agree
../scripts/up.sh && RPC=http://127.0.0.1:8999 node test/e2e.mjs; ../scripts/down.sh
FRCCR_RPC=<devnet RPC URL> node test/devnet-demo.mjs
node test/edge-demo.mjs         # edgenet, post-quantum fee payer
```

`bash tools/audit/run.sh` runs every check in one go. What each check covers, and where it stops, is in
[SOUNDNESS.md](SOUNDNESS.md). To build on FR-CCR, start with [docs/INTEGRATE.md](docs/INTEGRATE.md).

## Documents

- [whitepaper/frccr-whitepaper.pdf](whitepaper/frccr-whitepaper.pdf): the protocol. What the account stores, what each
  instruction does, how a wallet decides, what an attack costs, and the measurements.
- The research paper (the model, the theorems and their proofs) is going to IACR ePrint. Until then,
  [proofs/PAPER-MAP.md](proofs/PAPER-MAP.md) maps each of its claims to the file that checks it.

## Licence

Apache License 2.0: see [LICENSE](LICENSE). Copyright 2026 Adelos Labs.

## Contact

Adelos Labs, info@adeloslabs.com. Security reports: [SECURITY.md](SECURITY.md).
