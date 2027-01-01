# @adeloslabs/frccr

JavaScript SDK for FR-CCR: Solana accounts that answer only to a hash. No ed25519 key and no lattice key stands behind
the account. The program signs for it after a commit, a wait for finality and a reveal, so a quantum computer that
breaks signatures has nothing to break.

- `@adeloslabs/frccr`: every encoding, instruction builders, account decoders (an independent implementation, checked
  against the Rust vectors).
- `@adeloslabs/frccr/wallet`: the stateless wallet. A device holds only its key; each decision is recomputed from the chain,
  and a credential is released only from a finalized view every configured provider agrees on.
- `@adeloslabs/frccr/wasm-wallet`: the same wallet with its decisions made by the Rust core, compiled to WebAssembly and
  bundled. Use this one.
- `@adeloslabs/frccr/enroll`: the optional directory from an ordinary wallet address to its FR-CCR account.
- `frccr` command: protect a program's upgrade authority with an FR-CCR account.

TypeScript types are included. Node 20 or later.

## Quickstart (devnet)

```sh
npm install @adeloslabs/frccr @solana/kit @noble/hashes
FRCCR_RPC=https://your-devnet-rpc PAYER=~/.config/solana/id.json node quickstart.mjs
```

`examples/js/quickstart.mjs` in the repository makes an account, funds it and sends a payment out of it, in about 40
lines. The payer pays fees and deposits and has no authority over the account.

```js
import * as F from '@adeloslabs/frccr';
import { loadCore, WasmWallet } from '@adeloslabs/frccr/wasm-wallet';

await loadCore();
const wallet = new WasmWallet({ key, params, rpc, payer, finalRpcs: [rpcA, rpcB] });
const out = await wallet.run({ requestId, kind: { type: 'transfer', to, lamports: 10_000_000n } });
```

## Things to get right

- **Parameters are fixed at registration.** Read an existing account's parameters from the chain (`decodeVault`)
  rather than assuming yours; a commitment under the wrong parameters can never be revealed and burns a paid attempt.
- **One request id per payment.** The program refuses an id among the last 32 it executed, so resuming a run with the
  same id never pays twice. A new id is a new payment.
- **More than one provider for `finalRpcs`.** Rule D waits until every one of them shows the same finalized account.
- **Keys are 64 bytes.** Keep the recovery key off the device.

**Prototype, not audited.** The checks so far are automated (proofs, property tests, fuzzing, cross-language vectors); no outside firm has reviewed it.

On edgenet, pass `pqWitnesses: false` until its program is upgraded.

Program (devnet and edgenet): `678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe`. Specification, proofs and the automated checks:
https://github.com/AdelosLabs/frccrprotocol

Apache-2.0. Adelos Labs.
