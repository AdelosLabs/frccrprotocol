# Integrating FR-CCR

An FR-CCR account is a program-derived address (PDA) of the FR-CCR program, named by a label derived from its owner's
key. When its owner commits to and then reveals an `invoke` action, the FR-CCR program calls your program with that PDA
as a signer. So **any program can require FR-CCR approval without a new dependency**: store the PDA as an authority and
check that it signed.

## 1. Make an FR-CCR account an authority in your program (Anchor)

```rust
#[account]
pub struct Config { pub authority: Pubkey /* the FR-CCR account PDA */ }

#[derive(Accounts)]
pub struct AdminOnly<'info> {
    #[account(has_one = authority)]
    pub config: Account<'info, Config>,
    pub authority: Signer<'info>, // signs only when its owner revealed an action calling this instruction
}
```

The owner commits to an action like this (JavaScript SDK):

```js
const kind = { type: 'invoke', program: F.addrBytes(MY_PROGRAM), programAddress: MY_PROGRAM,
  metas: [{ address: config, pubkey: F.addrBytes(config), isSigner: false, isWritable: true },
          { address: vault,  pubkey: F.addrBytes(vault),  isSigner: true,  isWritable: false }],
  data: myInstructionData };
await wallet.run({ requestId, kind });
```

Every account and byte of the call is inside the commitment, so the relayer that submits the reveal cannot change any of
them.
What the relayer does choose is the rest of the transaction. So put price bounds (minimum out, deadline) inside the
call's data, and never treat the account's signature as approving the instructions around the call:
`docs/REVEAL-TRANSACTION.md`.

## 2. Protect an upgrade authority (no code change at all)

```sh
node client/cli.mjs init --name team --cluster devnet
node client/cli.mjs protect <PROGRAM_ID> --name team --yes
node client/cli.mjs upgrade <PROGRAM_ID> target/deploy/my_program.so --name team
```

After `protect`, the deploy keypair can no longer upgrade the program: the loader refuses it. Only a commit and reveal
from the FR-CCR account can.

**The one program this cannot upgrade is FR-CCR itself.** The reveal runs inside the FR-CCR program, and the loader's
`Upgrade` takes the program being replaced as a writable account. A transaction may not both invoke an address and mark
it writable, so the reveal transaction cannot be built (found on devnet, 13 December 2026: every attempt committed and
no reveal could be sent). The account still controls the authority, through a route of three steps:

```sh
node client/cli.mjs release <FRCCR_ID> --to <KEY> --buffer <BUFFER> --name team --yes   # commit and reveal SetAuthority
solana program upgrade <BUFFER> <FRCCR_ID> --upgrade-authority <KEY file>
node client/cli.mjs protect <FRCCR_ID> --name team --yes
```

`SetAuthority` names the program's data account, not the program, so the release reveal builds. Between the first and
last step, about a minute on devnet, `KEY` alone can upgrade FR-CCR: an Ed25519 key, so for that minute the program is
as safe as a classical deploy key, and no worse. Stage the buffer and hash it (`solana-verify get-buffer-hash`) before
releasing, so the window is as short as the network allows.

Closing that minute needs the approval and the upgrade in different transactions: a small upgrader program holds the
authority; one reveal records an approval for a buffer hash in the upgrader's account; a second transaction, which
does not invoke FR-CCR, makes the upgrader check the approval and the buffer's hash and call `Upgrade` with its own
signer. Built and tested on a local validator (13 December): `programs/upgrader`, `docs/UPGRADER.md`.

## 3. Faster everyday use

| Need | Use |
|---|---|
| Several things at once | `{ type: 'batch', items: [...] }`: up to 8 actions under one commit and one reveal |
| Pay whoever relays the reveal | `{ type: 'tip', lamports }` inside a batch. The amount is committed; the recipient is whoever submits |
| One-transaction transfers for small amounts | `session_grant` a short-lived ed25519 key with a lamport cap and an expiry slot, then `session_transfer`. The hash-only key can `session_revoke` at any time, and rotation ends every session |

A session key is a classical key, so it is exposed to a quantum attacker for its lifetime, up to its cap. Keep caps
small and expiries short, and keep large or rare actions (upgrades, withdrawals, rotations) on the hash-only path.

## 4. Wallets

- **Rust** (`crates/frccr-wallet`): the decision logic with no I/O, for native apps. Build for the browser with
  `scripts/build-wasm.sh` (66 KB module, plain exports, loaded with `WebAssembly.instantiate`).
- **JavaScript** (`client/wasm-wallet.mjs`): fetches the two views, asks the Rust core what to do, sends.
- Keys are 64 bytes. A device needs nothing else: no state, no coordination between devices.
- Configure at least two independent RPC providers for the finalized view.

## 5. Indexers and other chains

Each executed action emits an `Authorized` event: label, epoch, track, cell, attempt, and a 384-bit digest of the
action. See `CROSS-CHAIN.md` for carrying it to other chains.

## 6. Finality witness

A reveal passes the vote accounts of a few large validators. The program accepts it only when their `root_slot` (set by
the runtime from verified Alpenglow finalization certificates) has reached the attempt's close, or once the slot is
32 slots past it. The SDK picks the three largest validators automatically.

## 7. Stake accounts, and moving to a native post-quantum signer later

**Stake.** A stake account's stake and withdraw authorities can be any address, so they can be an FR-CCR account. The
owner hands them over once with the Ed25519 key (`solana stake-authorize <stake> --new-stake-authority <fr-ccr account>
--new-withdraw-authority <fr-ccr account>`). After that the stake never moves and the Ed25519 key has no power over it:
delegate, deactivate, withdraw and re-authorize are `Invoke` actions on the stake program, committed and revealed like
any other. `client/test/stake-demo.mjs` does all of this on a local validator (5 checks).

**A native scheme later.** Anza's plan gives Solana user-chosen signature schemes, with an address derived from the
scheme and the public key. When that ships, an FR-CCR account moves to it with the actions it already has:

1. a `Transfer` of its lamports to the new address;
2. an `Invoke` of the stake program's `Authorize` for each stake account, naming the new address;
3. the same for any upgrade authority it holds (the loader's `SetAuthority`) or program-specific authority;
4. all of it in one `Batch`, so one commit and reveal moves everything at once, or nothing.

Nothing in the program needs to change for this. The reverse direction also works: an address under any future
scheme can make an FR-CCR account its authority, so hash-only control stays available next to whatever is native.
