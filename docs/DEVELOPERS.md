# Building on FR-CCR

What a developer installs, the shortest path to a working account, and how releases are cut.

## Packages

| Package | What it is | Use it for |
|---|---|---|
| `@adeloslabs/frccr` (npm) | JavaScript SDK with TypeScript types: encodings, instruction builders, decoders, the stateless wallet, the Rust core as WebAssembly, and the `frccr` command | apps, scripts, backends |
| `frccr-core` (crate) | hashing, encodings, flat and banded trees, canonical actions | anything that must agree with the program byte for byte |
| `frccr-wallet` (crate) | the wallet's decisions (Rules D and D2) with no I/O | native and embedded wallets |
| `frccr-engine` (crate) | multi-provider RPC, transactions and the commit, wait, reveal loop around `frccr-wallet` | native apps and services |
| `frccr-fnvrfy` (crate) | FN-DSA-512 verification sized for the Solana VM | programs that check Falcon signatures |
| `frccr-falcon` (crate) | Falcon-512 session keys derived from the owner's key | quick pay without a second secret |

## Two minutes to a payment (devnet)

```sh
mkdir try-frccr && cd try-frccr && npm init -y && npm pkg set type=module
npm install @adeloslabs/frccr @solana/kit @noble/hashes
curl -O https://raw.githubusercontent.com/AdelosLabs/frccrprotocol/main/examples/js/quickstart.mjs
FRCCR_RPC=https://your-devnet-rpc PAYER=~/.config/solana/id.json node quickstart.mjs
```

It makes an account with the banded tree, registers it, funds it with 0.05 SOL and pays 0.01 SOL out of it. On
26 December 2026, from a packed tarball installed into an empty folder, the payment was final in 6.5 seconds, its
reveal an ordinary 709-byte transaction: `committed > revealed > done` (a `waiting` step shows when the window's
close is not yet final). The log and every transaction are in
[evidence/quickstart-2026-12-26](evidence/quickstart-2026-12-26/).

## What trips people up

- **Parameters are fixed at registration.** For an existing account, read them from the chain (`decodeVault(...).params`)
  and pass those. A commitment under other parameters can never be revealed and burns a paid attempt.
- **One request id per payment**, 16 random bytes. Re-running with the same id never pays twice; a new id is a new
  payment.
- **Give `finalRpcs` more than one provider.** A credential is released only when every one of them shows the same
  finalized account.
- **On edgenet, pass `pqWitnesses: false`** until its program is upgraded. Its older program refuses the checkpoint
  and the stakes table the wallets now pass by default (NotAVoteAccount).
- **Reveals use the ordinary format when they fit** (1,232 bytes; a banded attempt-0 reveal does, at about 709 with
  three vote witnesses, and about 775 with the checkpoint and the stakes table the wallet now adds by default) and
  the 4,096-byte v1 format when they don't (a flat-tree reveal with its finality proof, about 1,439). Ordinary
  transactions are the ones every wallet, explorer and indexer reads. Pass `txVersion: 0` only on a cluster without
  v1, and expect flat-tree reveals to fail there. On mainnet, where the wallet may pass up to 24 validators, toward
  half the stake, a reveal goes to v1.
- **Keys are 64 bytes.** Keep the recovery key off the device that holds the main key.

To make your own program accept an FR-CCR account as its authority, see [INTEGRATE.md](INTEGRATE.md).

## Releasing (maintainers)

Releases are cut from the public repository only. Everything is a prototype and not audited, and every package page
says so.

npm:
1. From the repository root, `bash scripts/build-wasm.sh` so the bundled core matches the crates. `npm pack` refuses
   to run without it.
2. In `client/`, `npm pack`, install the tarball into an empty folder and run `examples/js/quickstart.mjs` on devnet.
3. Remove `"private": true` (it is there so nothing is published by accident) and `npm publish`. For later releases,
   bump the version first.

crates.io, from the workspace root, with Cargo 1.90 or later (it packages crates that depend on each other in one go):
1. `cargo package -p frccr-core -p frccr-wallet -p frccr-fnvrfy -p frccr-falcon -p frccr-engine` builds each crate
   from exactly the files it would upload.
2. `cargo publish` the same list. crates.io keeps every version forever: a mistake is yanked, never deleted.
