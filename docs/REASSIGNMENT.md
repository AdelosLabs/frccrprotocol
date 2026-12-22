# Reassigning a dead ed25519 address to FR-CCR (prototype)

**Status: a prototype on a patched local validator. Solana does not have this rule.** On every real cluster the
FR-CCR program built without the `reassign-prototype` feature behaves exactly as before, and a prototype build that
tries to sign as an old address is refused by the stock runtime ("signer privilege escalated").

## The idea

Once ed25519 is broken, a signature from an old address proves nothing, but the address still holds funds, token
accounts and authorities in other programs. Moving all of that to a new address is a migration nobody finishes. The
proposal discussed on X (21 December 2026) is to let a program sign for such an address through `invoke_signed`:
with ed25519 dead there is no key to collide with, so the program becomes the address's only authority.

A program cannot reach an existing address through ordinary seeds: a PDA is a SHA-256 output, and finding seeds that
hash to a given address is a preimage search. So the authority has to come from a lookup. FR-CCR already has the lookup:
the enrollment registry (`programs/enroll`), a write-once entry, signed by the old key while ed25519 still works, that
names one FR-CCR account and records the slot it was made in.

## The rule (runtime side, `tools/reassign/agave-v4.4.2-reassign.patch`)

In a cross-program call, signer seeds `[b"ed25519-reassigned", A]` from program `P` make `A` a signer when:

1. the transaction holds the registry entry for `A` (the PDA `["enroll", A]` of the enrollment program), owned by that
   program, with its magic and with `A` as its owner field;
2. the entry was made before the cutoff slot (`FRCCR_REASSIGN_CUTOFF_SLOT` in the prototype; a feature activation slot
   in a real version), so a forger who appears after Q-Day cannot enroll an address they do not own;
3. the account the entry names is owned by `P`, so only the program that account belongs to can use the entry.

Anything else falls through to the ordinary PDA derivation, unchanged. The patch is 54 lines in
`program-runtime/src/cpi.rs`, inside `translate_signers`.

## The program side (`programs/frccr`, feature `reassign-prototype`)

An `invoke` action may name a signer other than the account's own PDA only if the registry entry for that signer names
this FR-CCR account; the entry follows the call's accounts in the reveal and is checked by the program before the call.
The action itself, including the old address as signer, is inside the commitment like any other, so a relayer cannot
change it. The program then calls with two signer seed sets: its own PDA's and `[b"ed25519-reassigned", A]`.

## The demo (`client/test/reassign-demo.mjs`)

Run on 21 December 2026 (logs in `docs/evidence/reassign-2026-12-21/`), with FR-CCR at commit 5aa3497 plus
`tools/reassign/frccr-side.patch`, built with `--features reassign-prototype`, and the enrollment program.

On Agave 4.4.2 patched with the rule (`FRCCR_REASSIGN_CUTOFF_SLOT=450`), 7 of 7 checks:

1. An everyday ed25519 wallet holding 5 SOL enrolls at slot 75, naming a new FR-CCR account.
2. The cutoff passes. A second wallet enrolls after it; the registry accepts the entry, as it should.
3. The old address pays 1.5 SOL to a new recipient (5.0 -> 3.5 SOL) through a commit and reveal of the FR-CCR
   account. The transaction carries one signature, the fee payer's, and none from the old key. The runtime logs
   `reassigned: 678bT... signs as 8vZnD... (entry slot 75 < cutoff 450)`.
4. The wallet enrolled after the cutoff gets nothing: the runtime refuses to sign (`MissingRequiredSignature`).
5. Another FR-CCR account cannot sign as the old address, because the entry names the first account (6014).

On the stock Agave 4.4.2 validator, the same prototype build fails closed: the reveal is sent and refused with
`PrivilegeEscalation` ("signer privilege escalated"), and nothing moves (stock-validator.log, 3 of 3).

The program side stays a patch, not part of the program's source: the deployed program and its verified hash are
unchanged.

## A limit that a real version keeps

The registry is write-once, and an entry is signed by the old ed25519 key. So whoever holds that key before Q-Day
decides where the address goes: someone who has stolen it (a leaked seed, a compromised device) can enroll first, name
their own FR-CCR account, and hold the address for good, because the owner cannot overwrite the entry and after the
cutoff nothing else can sign for it. Reassignment protects an address from a future quantum forger; it does not
protect it from a thief who already holds the key. An owner who suspects a leak should move the funds to a fresh
account, not enroll the old one. A real version could add a challenge window in which a second, conflicting entry
freezes the address instead of letting the first one win, at the cost of letting a thief freeze an honest owner.

## What a real version needs

- The rule in the runtime behind a feature gate, with the cutoff as the activation slot, and a fixed registry address.
- A decision on what "dead" means for the old key: the prototype does not disable ed25519 signatures from enrolled
  addresses; a real version would refuse them after the cutoff, or the old key could still sign alongside.
- The cutoff read once, from consensus. The prototype reads `FRCCR_REASSIGN_CUTOFF_SLOT` from the validator's
  environment on every cross-program call, so two validators with different values would disagree on the same
  transaction. A real version takes it from the feature's activation slot, the same for everyone.
- The authority bound to the call, in the runtime. The prototype only checks that the account the entry names is
  somewhere in the transaction and owned by the calling program, and leaves "this call is for that account" to
  FR-CCR's own check (`reassign::names`, demo check 5). Any instruction of the same program in that transaction meets
  the runtime's condition. A real rule should require the named account among the calling instruction's own
  accounts, so the binding holds whatever the calling program does.
- The lookup paid for. The patch derives the entry's address with `find_program_address` on each call and charges no
  compute units for it; a real version charges it like any other syscall work, or takes the entry's address as given
  and checks it.
- The same check in the Pinocchio build, the proofs extended to the new signer, and an audit. Theorem 1 and the
  Tamarin model assume the only signer FR-CCR produces is the account's own PDA; a reassigned signer is a new
  authority they do not cover yet.
