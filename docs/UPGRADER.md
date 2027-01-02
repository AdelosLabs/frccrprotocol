# The upgrader: FR-CCR upgrading itself

`programs/upgrader`.

## Why

An FR-CCR account cannot upgrade the FR-CCR program inside its own reveal. The reveal invokes the program, and the
loader's `Upgrade` takes the program being replaced as a writable account; Solana refuses a transaction that both
invokes an address and marks it writable. Found on devnet on 13 December (`docs/INTEGRATE.md`). Until now the route was
release, upgrade, protect, which leaves the authority with an ordinary key for about a minute.

## How

The approval and the upgrade go in separate transactions.

1. **Approve** (a reveal). The FR-CCR account calls the upgrader with a buffer and the SHA-256 of its executable. The
   reveal invokes FR-CCR and the upgrader; it never names the program account.
2. **Execute** (a plain transaction, anyone may send it). The upgrader checks the approval, hashes the buffer again and
   calls the loader's `Upgrade`, signing as the record. It never invokes FR-CCR.

Each (program, owner) pair has its own record, at the PDA `["upgrader", program, owner]`, and the record's address is
the upgrade authority. Anyone may create a record, and that is safe: a record made by someone else for the same
program has another address, so the loader refuses every upgrade it signs (tested: `IncorrectAuthority`).

The hash is the one `solana-verify` prints: SHA-256 of the executable with trailing zeros removed. Check a build with
`solana-verify get-executable-hash`, and the approval binds exactly those bytes. `Approve` also requires the record to
hold the buffer already, so no one else can write to it.

Instructions: `Create`, `Approve`, `Execute`, `Cancel`, and `Handover` (the owner moves the authority of the program,
or of a buffer the record holds, to another key). Layout and accounts are in the program's header comment.

## Use

```sh
node client/cli.mjs take <PROGRAM_ID> --upgrader <UPGRADER_ID> --name team --yes        # record + SetAuthority, one reveal
node client/cli.mjs upgrade <PROGRAM_ID> new.so --upgrader <UPGRADER_ID> --name team    # approve in a reveal, then execute
node client/cli.mjs execute <PROGRAM_ID> --upgrader <UPGRADER_ID> --buffer <BUFFER>      # resend the execution if needed
node client/cli.mjs give <PROGRAM_ID> --upgrader <UPGRADER_ID> --to <KEY> --name team --yes
```

## Cost (local validator, 13 December)

| Step | CU |
|---|---|
| Approve, inside the reveal | 15,898 of the reveal's 31,554 |
| Execute, hashing a 247,920-byte binary | 141,486 (the CLI asks for 600,000) |

## Tests

- `client/test/upgrader.mjs`: 21 checks with a plain-key owner. Execute before approval, approval by a stranger, a
  buffer the record does not hold, a wrong hash, a wrong spill account, cancel, an attacker's own record for the same
  program (the loader refuses it and the program is unchanged), a used-up approval, handover by a stranger and by the
  owner.
- `scripts/upgrader-test.sh`: the FR-CCR program at its real address, protected by an FR-CCR account and running the
  Pinocchio build, is put under the upgrader, upgraded to the Anchor verifiable build (hash checked after finality),
  and handed back out by a reveal on the upgraded program.

## The upgrader's own authority

The upgrader is an ordinary program, so an FR-CCR account protects it the usual way (`protect`), and upgrades it with
one commit and reveal: the reveal invokes FR-CCR, not the upgrader. Burning its authority instead would freeze its
code for good.

## Devnet

The upgrader runs on devnet only. Edgenet's FR-CCR program, deployed fresh on 24 December 2026 after the cluster was
reset, has an ordinary key as its upgrade authority (docs/GUARD.md, section 8).


Done on devnet 13 December 2026: FR-CCR is held by the record `BgAQeWdpPqHhDRrMBu9QE3UzEjXj2KePpVjwFtyATe6` (owner `frccr-self`), the upgrader by `frccr-self`.

21 December 2026: the upgrader was upgraded by `frccr-self` with one commit and reveal to `7ecfe236...`, which
adds the fix for lamports a stranger sends to a record address before it exists (it was `e07bc1c6...`).

21 December 2026: the IDL was published on devnet with program-metadata (seed `idl`, metadata account
`FRRQQhmoRmSYCL3SNUPRPRGZSPk2XdZtMD7BKrqwzG6x`), so explorers decode FR-CCR's instructions. Writing it needs the
program's upgrade authority, so for a few minutes the authority went out of the record and came back: `give` to the
hub key, `program-metadata write idl`, `solana program set-upgrade-authority` to `frccr-self`, then `take`. The IDL
read back from chain matches `idl/frccr.json` exactly. A later IDL change repeats the same four steps; they were repeated
later on 21 December for the new veto description, and the read-back matched again. On 1 January 2027 they were
repeated for the quantum-strict release (error 6017, the reveal's witnesses, and error 6038, which had been missing);
the read-back matched, the metadata account has no extra authority, and the program hash stayed `12af4797...`.
That time the window was 45 seconds, from 11:52:58 to 11:53:43 UTC, and for those 45 seconds the upgrade authority
was the hub key `Hk3Eo6rZJSeSD1MMXmwyaVRFiSrrYMCq686Q3XzL6D44`, an ordinary Ed25519 key. The four transactions:
`give` `3SWzvbatqAWZDDgQ4uT6CfboYC5CRgV6zZQ5gxUS8Zik7J3R7uVufXjR8Qy73sc1fzUbyrckeEVT5qw6tfguhUBR` (11:52:58), the IDL
write `3swry3NnskN2eepXtNicJ6UjvM6MjdHGJN6iNyFRvUjjVcqTrucj2kSLgS8XRG5KuZUFP9ELvUAXBg5UwVrDPPEf` (11:53:31), the
authority back to `frccr-self` `25tUEX2JXG4PUAeuegF8WEbf6BLDnHPrnhyBboysYD5JRQc2GsP3XiPeaD9J6skiU4oBNQvsvz3FFHrRqE2iYuwp`
(11:53:34) and `take` `4ighUwmfcRyDfXNNtRZVJXcGP17yiHm6hprVk1a1d7ob9qgytgZvm2Vj4eUYS2UaK2nhMoFaYpadSKAkSY2Vv9Ny`
(11:53:43).

**The IDL without the window (on devnet since 2 January 2027).** program-metadata lets a program's upgrade
authority rewrite its canonical metadata, and the record is that authority, so the upgrader now writes the IDL itself
and the four steps above go away. Anyone stages the new IDL in a program-metadata buffer. The owner approves
SHA-256(encoding, compression, format and data source bytes, then the buffer's data) for the program's canonical IDL
account with `ApproveMeta` (5), inside a reveal like any approval. Anyone then sends `ExecuteMeta` (6), which hashes the
buffer again (the buffer's own authority could change it after the approval, and program-metadata does not make it
sign), spends the approval and calls SetData with the record signing. An IDL approval cannot be spent as an upgrade or
the other way round. The two kinds share the record's one approval slot, so approving an IDL replaces a pending
upgrade approval and the other way round; nothing is lost, the replaced one is simply approved again. The record can
still hand the program to another key (`give`, instruction 4), but only when the account signs that inside its own
reveal, and republishing the IDL no longer needs it. The live IDL account has no authority of its own (checked on devnet: the field is empty), so once
this is deployed no ordinary key can change FR-CCR's IDL at all. `client/test/upgrader-meta.mjs` runs it on a local
validator against program-metadata as deployed on devnet: 22 checks, including an ordinary key refused by
program-metadata, bytes changed after approval, a different format, the wrong IDL account, and both kinds of approval
kept apart; `scripts/upgrader-idl-test.sh` runs the whole `cli.mjs idl` path through a reveal. For a program's first
IDL, publish it at deploy time, while the deploying key holds the authority anyway, then `take`.

Who upgrades the upgrader matters here, or the window only moves. Its upgrade authority is `frccr-self`
(`3kkgTFhgqZL9thybYvyVkLb5Wsm1UxPf9ZGZ1oNnfH5H`, an account owned by the FR-CCR program, not a keypair), and it is
upgraded with one commit and reveal in which the account signs the loader's upgrade itself, so no ordinary key holds
the upgrader either. The buffer is written by an ordinary key before it is handed over, so `cli.mjs upgrade` reads it
back from chain once it is held and refuses to approve unless it holds the reviewed executable.

On devnet, 2 January 2027 (UTC). The verifiable build of the upgrader is `64bd01ed...` (the same on two clean builds;
the previous commit rebuilds to the live `7ecfe236...`, so the change on chain is exactly this one). `frccr-self`
made room (`313Fb4dbnAdv9d1XweFi5foSgTZg2Pxvnuo12KBWYFFvwMmPjzWk9oRLtJzXQxNDHCP2XExYjWN68obxx79Qa82y`, 03:09:01, an
extend, which changes no code) and upgraded it in one reveal
(`R8AwXEAkf6RRYXpWiFC41RrWSQnNEbVgX5SmtAJBN1k5oLxit3pJjf5kPnPZhZZZadTXgSunjjYWvSySuUXQ3JB`, 03:09:46); its authority
stayed `frccr-self`. Then FR-CCR's IDL was republished from `idl/frccr.json`: the approval inside a reveal
`55nTcbH5n93dgBREaQBV6TnmkJrBx2KDAEDCmRTLCzQLoip4GvmTbCitkFf3vURTZEfLkkiDEeosPf2KVbSqtQjs` (03:10:48) and the write,
signed by the record, `3FKAEWvXPs5f9hBp8XKZEr3coGJTgW5u1zUZv7oVhbricX86hLizFLLM45od2QUcosFF2QPV8VUCaM79R1fkXiEx`
(03:10:51). FR-CCR's upgrade authority was the record `BgAQeW...` before and after, no transaction touched it in
between (the program data account's previous transaction is still the `take` of 1 January above), the program hash
stayed `12af4797...` and its last deployed slot stayed 539435316. The IDL read back from chain inflates to
`idl/frccr.json` byte for byte, the metadata account still has no authority of its own, and the approval is spent.

`bash scripts/upgrader-devnet.sh`, once. It builds both programs verifiably (the upgrader's hash is `64bd01ed...`
since 2 January 2027, the same on every build), deploys the upgrader from `target/verifiable/frccr_upgrader.so`, has `frccr-self` protect it,
and puts FR-CCR under it with `take`. Each step checks what is already done, so it can be rerun. After that, FR-CCR's
own upgrades are `bash scripts/verified-build.sh --deploy`, and no ordinary key holds its authority at any point
during an upgrade, and since 2 January 2027 none holds it to republish the IDL either: `node client/cli.mjs idl
<program-id> idl/frccr.json --upgrader ID --name frccr-self` (above).
