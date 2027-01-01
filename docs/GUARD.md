# The guard: hold and veto, and the protections built on it

Status: specification for protocol version 1.1. Code: `crates/frccr-core/src/guard.rs` (shared by both programs),
`programs/frccr`, `programs/frccr-fast`. Proof: `proofs/ec/HoldVeto.ec`.

FR-CCR stops anyone who lacks the owner's key. The guard limits what someone who *has* the everyday key can do: a thief
with the whole everyday seed, malware on the owner's device, or a person forcing the owner to pay. Everything here is
hash-only and enforced by the program; no third party, no new cryptographic assumption.

## 1. The rule

Each account may carry a **policy**: an outflow cap `V` lamports per window of `L` slots, a hold time `T` slots, an
optional allow-list of up to four addresses (section 9), and an optional deposit floor.

- An action **inside** the policy executes on reveal, as today.
- An action **outside** it does not execute on reveal. The reveal still consumes the cell, but the program only records
  the action's digest and a maturity slot `T` later. After maturity anyone may execute it (`execute_held`), passing
  the action bytes, which must hash to the recorded digest.
- Before maturity, **any veto credential** cancels it, once.

Spending outside the policy needs the everyday key and `T` slots of silence from every key. Stopping it needs any one
key, once. The attacker needs everything for a long time; the defender needs one thing for a moment.

An account with no policy (every account before 1.1, and any account that never sets one) behaves exactly as before.

### What is outside the policy

| Action | Inside when |
|---|---|
| Transfer `to`, `l` | the window's outflow plus `l` stays within `V`, and the allow-list is empty or holds `to` |
| Tip `l` | the window's outflow plus `l` stays within `V`, and with an allow-list set, the action's tips add up to at most `TIP_FREE` (100,000 lamports) |
| Session grant (any scheme) with cap `c` | the window's outflow plus `c` stays within `V` (session budgets count inside `V`), and no allow-list is set |
| Invoke | never: under a policy every call to another program is held (section 8). A bound still sets what it may take, which counts against the window when the held call executes |
| Session revoke, device revoke, Noop | always (they only take authority away) |
| Set policy | the new policy is no looser in every field (lower or equal `V`, longer or equal `L` and `T`, higher or equal deposit floor, an allow-list that only removes entries and is not dropped; adding any entry, the first included, is held) |
| Rotate (main or a device), set guardians, set duress, set heir, add device, turn the policy off | never |
| Rotate on the recovery track | always: the recovery path already waits about seven days |

A batch is held if any item is. One action may be held at a time; a second outside-policy reveal while one is held is
refused (`HoldBusy`), and refused before its cell is consumed.

Every window and hold is bounded (at most `guard::MAX_SLOTS`, about 28 days), and a rotation on the recovery track
clears the whole guard, so a thief who tightens the policy to the limit can delay the owner but never freeze the
account for good.

### Vetoes, and rank

Veto credentials:

1. **The everyday key** (main track or a device branch): a `Veto` action (tag 18), committed and revealed like any
   other action. It cancels the held action and any heir claim and moves nothing, so it executes at once even on a
   locked account. A bare `veto` instruction from these tracks is refused (`WrongTrack`, 6002).
2. **The recovery key**: a bare reveal of the recovery track's current credential. It also **locks** the account: held actions cannot mature, and
   every value-moving action is held, until the recovery track rotates the keys. This is the rank that settles Fable's
   open point: a thief holding the everyday seed can veto the owner, but the owner's recovery veto outranks it.
3. **A guardian** (up to two): a hash-chain credential that can veto and do nothing else. A guardian veto pays a
   deposit to the account, so griefing costs the guardian.
4. **The duress code**: a hash-chain credential that vetoes and locks, exactly like the recovery veto, while the owner's
   wallet shows nothing unusual.

While the account is locked, the everyday key and its devices can no longer cancel a recovery claim, so the owner's
recovery key always reaches the rotation: the claim runs its full wait, the account moves to its recovery track, and
the rotation there clears the lock.

Why the everyday key does not use a bare reveal: it would be tempting to argue that a copy taken from the mempool
could only veto again, but that is wrong. A veto the adversary withholds, instead of including, leaves the attempt
current with its secret known, and the adversary commits its own action under that secret and reveals it after the
close: a forgery that needs no finality violation. Tamarin attacks that design (`proofs/frccr.spthy`, variant
`BARE_VETO`).

The recovery key's bare veto is safe for a different reason, and it sits outside the theorem that covers committed
actions, so it has its own argument. In main mode the recovery track cannot commit, so a withheld recovery veto or
claim can only be replayed as itself. The danger is recovery mode, where the recovery track commits. A bare reveal
exposes its secret when it is **sent**, not when it is accepted: a veto the program refuses (for example `ClaimPending`,
6025) still publishes the credential it carried. So the rule cannot rest on what the program accepts. It rests on two
things:

- **Every way into recovery mode skips** the recovery attempt that was current: the main track running out, and a
  finished claim (`frccr_core::machine::enter_recovery`). Attempts only move forward, so every attempt a bare reveal
  ever exposed is at or below the current one, and recovery mode starts above all of them.
- **An accepted bare reveal keeps two attempts after it** (`frccr_core::machine::bare_spare`), so the skip always has
  an attempt to land on and the rotation always has a secret nobody has seen.

The wallets supply the third part: they send a bare recovery reveal only when the finalized view, identical across
every provider, shows main mode, no claim pending and two attempts left after the current one. Veto first, then claim. The argument needs
one thing from this rule: the attempt a wallet reveals is never ahead of the program's current one. A wallet that
trusted a single lying provider could be told the counter is further on than it is and reveal a future attempt, which
no skip can cover; requiring every provider to agree on the finalized account is the same assumption Rule D makes
everywhere else (the paper's term for providers that all misreport). A wallet that sends at the wrong moment with a
true view costs the owner one attempt and nothing else.

Checked in Lean (`proofs/lean/Frccr/Claim.lean`: `recovery_unexposed` with the owner free to send in any main-mode
state, `twin_no_skip` and `twin_no_finish_skip` for the versions without each skip, `twin_one_spare` for one spare
instead of two), in Tamarin (variants `NO_SKIP` and `NO_FINISH_SKIP`), in Kani
(`recovery_starts_past_every_exposed_attempt`) and on a local validator (`client/test/guard.mjs` G3d to G3f: the
refused veto is sent, the claim finishes, and recovery mode starts two attempts on).

A veto also cancels a pending inheritance claim.

## 2. The guarantee (proved in `proofs/ec/HoldVeto.ec`)

(a) **Safety of the hold.** If a held action executes at slot `s`, it was revealed at some `s0 <= s - T` and no veto
was accepted in `[s0, s]`.

(b) **Monotonicity.** The policy in force at `s` is no looser than any policy in force during `[s - T, s]`, unless a
loosening matured unvetoed.

(c) **Bounded loss.** While no held action executes, an adversary holding the entire everyday seed removes at most
`V` for each window it touches: over `t` slots from the start of the current window, at most `V * (floor(t / L) + 1)`
(`bounded_loss`). Nothing held can execute in that time if some device holding a veto credential reads the chain at
least once every `T - Delta_obs - Delta_inc` slots, since it vetoes first. The inside-policy drain stops when the
owner locks the account with the recovery key: a locked account pays nothing (`locked_pays_nothing`), so the loss is
at most `V * (floor(t / L) + 1)` for `t` the slots from the compromise to the lock. An everyday-key veto stops one held
action; it does not stop the drain, because the adversary still holds that key.

**`V` is lamports, and calls wait.** (c) bounds the account's own lamports, which is what `HoldVeto.ec` models. What
the account is the authority of beyond its lamports (its SPL token balances, a token account's owner, delegate or
close authority, a stake account's authorities, another program's state) can only be reached by a call to another
program, and under a policy every such call is held (section 8; `call_is_held` in `HoldVeto.ec`). So the everyday key
cannot reach any of it without waiting out `T`, and a veto stops it.

## 3. Outcome-bound actions

`Bound { expect, inner }` carries the balance changes the owner expects: for each listed account, the lamports or the
SPL token amount, a minimum and a maximum change. The program reads them before the inner action runs and after, and
reverts the whole transaction if any change falls outside its range. The accounts follow the action's own accounts in
the reveal, in order. Token amounts are read only from accounts owned by the Token or Token-2022 program.

This stops drainers and hidden effects: a signed-looking swap that would also empty the account cannot execute,
because the commitment already says what may change. Under a policy a bound `Invoke` is still held (section 8); the bound then
always being held.

## 4. Spoken read-back

`frccr_wallet::readback` renders the committed action bytes into words: the same bytes give the same words on every
device, amounts are spelled in full, and a recipient is a saved name plus three check words taken from the address
hash, never hexadecimal. The rendering is injective on the action class (tested over generated actions, as the codec is),
so two different actions never read the same. The wallet speaks the bytes it is about to hash; a second device reads
any held action it finds and offers the veto. Voice is output and command input only: there is no voiceprint, no
speaker verification and no deepfake detection, which the program could not check and which would make biometric data.

## 5. The protections built on the guard

- **Device branches.** Up to four devices may each hold their own main-authority track (tracks 2 to 5), with its own
  cells. Revoking a device (`RevokeDevice`) is immediate from the main key or any device; adding one is held. The
  recovery key's veto locks every device out of value-moving actions at once.
  A lost phone is cut off without rotating everyone's keys. Branches end with the epoch: a rotation clears them.
- **Duress code** (section 1, veto 4). In the wallet: a second passcode that opens a normal-looking wallet and locks the
  account in the background.
- **Inheritance.** The owner names an heir address, an heir chain and a wait (at least the recovery wait). The heir's
  claim starts the wait; any action by the everyday key, any veto, cancels it. After the wait anyone may finish it,
  which pays the balance above rent to the heir and freezes the account. A dead man's switch with no third party.
- **Guardians and shares.** Guardians veto only (section 1). The recovery seed can be split by Shamir's scheme over
  GF(256) in the wallet (`frccr_wallet::shares`): any `k` of `n` shares rebuild it, fewer reveal nothing, with no
  computational assumption at all.
- **Detection from the owner's devices.** No watchtower. Each wallet start reads the account and reports, in plain
  words with one action (veto): an attempt counter above zero that this device did not cause, deposits forfeited to the
  account, a held action or a claim it did not make, a guardian veto, a lock (`frccr_wallet::alarms`, read by
  `frccr_engine::Engine::alarms`; a wallet can show the most pressing one with a button that sends a veto).
- **Deposit floor scaled to value.** The policy may raise the base deposit `d0` for the account. Theorem 2 is
  parametric in `d0`, so the cost of freezing scales linearly with no new proof. Raising it is immediate; lowering it
  is held.

## 6. Quick pay without Falcon

`SessionGrantWots { root, expires_slot, cap }` grants a Winternitz one-time-signature session: `root` is a Merkle root
of 2^10 one-time public keys derived from the owner's key and the cell that makes the grant, which the program
records, so every grant has its own keys and any device finds them again from the chain. A payment signs `(program, label, epoch, seq, to, lamports)`
with leaf `seq - base` and is verified in one transaction: hash-only, no lattice. The vault's counter moves on after
each payment, so a leaf signs at most one executed payment; a second signature for the same leaf finds the counter past
it. Every device derives the same keys, so it stays stateless. Two devices racing the same leaf can expose a forgery
window for that one leaf, bounded by the session's cap, which counts inside `V`.

The seed is bound to the account label as well as the key, epoch, track and cell, so one key behind two accounts never
gives both the same one-time secrets. Measured on a local Agave 4.4.2 validator: a payment costs 118,029 compute units
with Anchor and 102,741 with Pinocchio (Falcon-512 quick pay: 228,349), in one version 1 transaction of about 2.5 kB (a 2,144-byte signature and a 320-byte
path). Building the 1,024-leaf tree takes about 45 s in the JavaScript client and is done once per grant; the Rust
engine builds it only for the cell the guard records.

## 7. Layout

The guard is a fixed 765-byte region at the end of the vault (`frccr_core::guard::LEN`), at offset 1200 of a
1965-byte account in both builds; `migrate` grows an older vault, which reads as "no policy". Offsets are in
`guard.rs`. The fast build derives 1200 from its own layout; the Anchor build asserts it at compile time and a test
serializes a real account to check the guard's bytes land there (`GUARD_AT` in `programs/frccr`); the wallet and the
client assert the same.

## 8. Actions the policy cannot value

The policy counts lamports leaving the account. An action that calls another program (a token transfer, a swap, a
stake change) runs with the account signing, so it can do anything the account is the authority of, and no lamport
count values that. So while a policy is on, or the account is locked, every call to another program is held for the
hold time, bound or not, and can be stopped like any held action (`guard::walk`; `call_is_held` in `HoldVeto.ec`).
A bound still matters: it is checked after the call runs, and its worst case is what the held call counts against the
window when it executes. Token transfers are bound to the exact drop in the sender's token balance, so a held one can
only ever move what it says.

The cost is that swaps and token sends wait out the hold while a policy is on. An account with no policy runs whatever
its everyday key signs, calls included.

**Until 22 December 2026** a call bound on the account's lamports executed inside the policy, and so could move the
account's tokens or change an authority it holds without waiting. Both deployments were upgraded the same day to the
verifiable build of commit d8d12a9 of the public repository (executable hash 8d3e1a10e3f971ca...): devnet through the upgrader record, edgenet
in transaction pxGB55geBF2R9rejaHKurMteThReXeMEEFRXy62HCwWSoCYewbKurq8s2SG1Ny93LxZ5irTwYtgKHm1m9GYuNtM. A program
built from an earlier commit still behaves the old way: on one, do not keep tokens or outside authorities in a guarded
account you rely on to bound an everyday-key compromise.

**The precise rule (23 December 2026, deployed 24 December 2026).** Holding every call is sound but blunt. The source now lets a
call run inside the policy when the guard can follow every account it is passed, and checks each of them after it ran
(`guard::snapshot` and `guard::after`, called from `reveal` in both programs; `CallIn` in `HoldVeto.ec`). It applies to
a top-level `Bound` on an unlocked account under a policy; anything else is held as before.

Both deployments run it since 24 December 2026, as the verifiable build of commit afbef9f of the public repository
(executable hash e7a819cf66a9dfd3d62b783f49944ce680fd4111d025823585aaf8c40636c279). That build also carries the program
check, the loader-owned account rule and the allow list of section 9 (commits d972396, 84ed922, 8853615 and afbef9f).
Devnet has since moved to the quantum-strict build `12af4797...` (1 January 2027, docs/QUANTUM-STRICT.md), which keeps
all of it. Edgenet still runs `e7a819cf...` (read back on 1 January 2027), so on edgenet pass `pqWitnesses: false`.
Devnet was upgraded through the upgrader record: approval in transaction
2UUNysd8iEdytafcdfzwuukoc8R4RnvJAsmSG1Pr3Ta2Qexaq72Mi3X9FmB9Y7Kyg9WbePtvunErPbH948uhxgfM, execution in transaction
AqVbkTmWBJ8Sjp5LD789bVBEcigytD4fSzxZ8y93vB37923S15JQANrNDrchkn5jB9Tt2GKQv2CoVNB8kPk7Y5f. Edgenet had been reset after
22 December, which removed the program and every account on it, so FR-CCR was deployed there fresh at the same address
in transaction 3mDAeGzDv2zaSUZnpR6C3jGUnJjT9PHHYGfwBLcma9uSjHuD9KcshNMy3CfBXXtsgnnx6matPNYvUFb7NDzSuhVy. Anyone can
check either: `solana-verify get-program-hash 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe` against the cluster returns
the hash above. Edgenet was reset after 22 December; its transactions before 24 December no longer resolve. Devnet's still do, and the 24 December runs are the current edgenet evidence.

Who can upgrade it differs. On devnet the upgrade authority is the upgrader record
`BgAQeWdpPqHhDRrMBu9QE3UzEjXj2KePpVjwFtyATe6`, so an upgrade takes a commit and reveal by the `frccr-self` account and
no ordinary key can do it (docs/UPGRADER.md). On edgenet the fresh deploy left the authority with the ed25519 key that
deployed it, `Hk3Eo6rZJSeSD1MMXmwyaVRFiSrrYMCq686Q3XzL6D44`, held by the maintainer: edgenet is a test cluster that
holds no value and has been reset once already, so its program is upgradable by an ordinary key, and nothing on edgenet
should be read as resting on the upgrader. The upgrader (`9vapdFp88d5S5CCRfXsuCZnDgrceMPsXY6LyevL2ZdCS`) runs on
devnet only, and the enrollment program has run only on a local validator (`docs/evidence/enroll-2026-12-22`); neither
is on edgenet.

Before the call:

- Every program its Invokes name, and every program account they are passed, must be System, SPL Token, Token-2022
  or on the policy's allow list; otherwise the call is held. An account counts as a program when its executable flag
  is set or when a loader owns it (BPF loaders 1 and 2, the upgradeable loader, Loader v4, the native loader), so the
  check still works if the flag is retired. A loader also owns accounts that are not programs, such as an
  upgradeable program's data account; passing one of an unlisted program holds the call, which errs on the safe side.
  This check is what keeps out value held at an address derived from the vault's key, such as a deposit in an
  escrow, a vesting or a staking program: that token account stores the program's address, not the vault's, so the
  checks below never see it as the vault's.
- Runtime assumption: a program can invoke only programs whose accounts are in its instruction's account list (Agave
  checks this on every cross-program call today). The check relies on it: with it, the list of programs named and
  passed bounds every program the vault's signature reaches. If a runtime ever let a program reach one it was not
  passed, this check would no longer be enough.

Then for every account the Invokes are passed, other than the vault itself:

- An account holding the vault's 32-byte key in its data is one the vault may control. It must be a plain SPL Token or
  Token-2022 token account (not a mint, not a multisig, not a nonce or any other program's account): otherwise the call
  is held. A Token-2022 multisig is told apart by its length, 355 bytes, as Token-2022 itself does: its sixth signer
  key covers byte 165, where an extended token account keeps its type, so that byte alone does not decide. Otherwise
  the call is held, because the guard cannot say what that authority allows. If it is writable, the program records every byte
  but its amount, the amount, and its lamports.
- Any other writable account must be owned by System, SPL Token, Token-2022, FR-CCR itself, or a program on the
  policy's allow list; otherwise the call is held.

After the call (the transaction reverts with `CallBrokeRule` if any fails): each recorded token account keeps every byte
but its amount, its amount does not fall, and neither do its lamports beyond the amount. A writable account the call
hands to the vault (a new token account it now owns) carries no delegate and no close authority but the vault's.

Wrapped SOL is the exception, and it is what makes a swap possible: the vault is owned by FR-CCR, so no called program
can take its lamports, and a swap spends SOL as wrapped SOL, a token amount. A wrapped SOL account of the vault's may
fall, by at most the `min` of its first `EXPECT_TOKEN` expectation, and a writable one with no such expectation makes
the call held. That allowance is counted against the window as lamports (`classify_with`; proved as `wsol_charged` in
`HoldVeto.ec` and `sound` in `Bound.ec`), on top of any lamport bound. So a swap from wrapped SOL to a token runs at
once inside the cap, and moving tokens out, approving a delegate, closing an account or changing an authority reverts.
Only SPL Token's wrapped SOL (mint `So11111111111111111111111111111111111111112`) gets this allowance. Token-2022's
wrapped SOL has a mint of its own and is treated as an ordinary token, so a cleared call cannot spend it at all. That
is stricter, not looser: a cleared swap that spends it reverts with `CallBrokeRule`, and one sent as a held call runs
after the hold.

Putting a program on the allow list (which also names who transfers may pay, `MAX_ALLOW` entries in all) states one
assumption: that the program recognises the vault's signature only through keys stored in the accounts it is passed,
never through addresses it derives from the vault's key. SPL Token, Token-2022 and the common AMMs work this way; a
program that keeps per-user state at a PDA of the user's key does not, and must stay off the list. Because of the
program check above, the assumption covers every program a cleared call can reach, not only the one it names. Tests:
the guard's unit tests (`a_cleared_swap_runs_inside_the_policy_and_counts_its_wrapped_sol`,
`calls_the_snapshot_cannot_follow_are_held`, `a_call_to_a_program_off_the_list_is_held_whatever_its_accounts`,
`a_token_2022_multisig_never_passes_as_a_token_account`, `an_account_handed_to_the_vault_must_come_clean`) and blocks
G11 and G12 of `client/test/guard.mjs` on both programs.

## 9. The allow list (23 December 2026, deployed 24 December 2026)

The list does two jobs that pull in opposite directions. It names the addresses a transfer may pay inside the cap
(with no list, any), and the programs a cleared call may reach (with no list, none: section 8). So putting the first
entry on an empty list narrows who transfers pay but widens what calls reach. Until this change the source counted
that first entry as a tightening and ran it at once: a stolen everyday key could list an escrow or a vault program
that pays whoever calls it, and call it inside the cap without waiting. Now every new entry waits out the hold, the
first included, and dropping the list (back to paying anyone) is held as before (`guard::tightens`). Proved in
`proofs/ec/Policy.ec`: callable and payable addresses grow only by executing a held change after its hold
(`reach_grows_only_by_exec`, `run_reach`), and the old rule is shown to widen at once (`old_rule_widens_at_once`).

With a list set, two actions that pay addresses the list never sees wait out the hold too:

- **Session grants**, of any scheme. A session key pays whoever it signs for, without the list. With no list, a grant
  inside the cap still runs at once.
- **Tips above `TIP_FREE`** (100,000 lamports in all, per action). A tip goes to whoever lands the transaction, so a
  thief can collect it. Small tips, which pay for priority, still run.

What the list still does not limit:

- A session granted before the list was set keeps paying anyone up to what is left of its cap. Revoke it (immediate)
  when turning a list on; the wallet should offer that in the same step.
- Wrapped SOL a cleared call spends goes where the listed program sends it, within the cap (section 8).

Tests: `a_new_allow_list_entry_is_held_even_the_first`, `with_a_list_tips_and_session_grants_wait`, and block G13 of
`client/test/guard.mjs`. No client predicts holds: the wallet reads the held action from the account after each reveal
(`frccr_wallet::alarms`), and it never adds list entries, only carries the list forward, so quick pay under a list
now shows as held.

## 10. Limits

- **The heir is paid in SOL only.** `heir_finish` pays the balance above rent and freezes the account. Tokens the
  vault owns, authorities it holds (an upgrade authority, a mint authority) and stake stay with a frozen account, out
  of the heir's reach. Until the heir path can hand those over, move them out of a guarded account that relies on
  inheritance, or keep only SOL there.
- **A mint's own authorities sit above the guard.** A Token-2022 mint with a permanent delegate lets that delegate move
  or burn any account of the mint, the vault's included, with no signature from the vault. A mint's freeze authority
  can freeze the vault's account. The guard cannot see or stop either; hold such tokens only if you trust the mint's
  authority. A transfer hook is the mint's too, but a cleared call that moves tokens out reverts whatever the hook does.
- **Token-2022 extensions.** An extended token account counts as the vault's only if every extension it carries is one
  of the account-side kinds the guard knows (`guard::ACCOUNT_EXTENSIONS`: transfer fee amount, confidential transfer account,
  immutable owner, memo transfer, CPI guard, non-transferable account, transfer hook account, confidential transfer
  fee amount, pausable account) and its TLV list parses to the end; anything else holds the call. The vault's key counts only in the account's owner,
  delegate or close authority field, never somewhere else in its data.
- **A held call runs without the after-check.** `execute_held` releases a held action after its hold and runs it with
  the account signing, like an account with no policy; only its Bound expectations are checked after it. That is the
  design: the owner had `T` slots to veto it. Veto anything you did not ask for (the wallet raises the alarm).
- **An account passed twice is checked once.** The runtime gives both copies the same data; the guard records it once,
  as writable if either copy is, and checks it after the call against that one record
  (`an_account_passed_twice_is_checked_once_as_writable`).
- **A cleared swap into a transfer-fee mint always reverts.** The fee withheld on the receiving account changes bytes of
  its transfer-fee extension, and the after-check compares every byte but the amount, so the call reverts with
  `CallBrokeRule`. The owner loses the attempt and nothing else: the action's secret cannot be reused, because the
  commit window has closed. Such a swap goes through as a held call, or from an account with no policy.
- **A Bound is a top-level wrapper only.** The decoder refuses a Bound inside a Batch or another Bound, and the guard
  holds one if it ever saw it (`a_bound_below_the_top_is_held`), so a bound is never read for less than it covers.

## 11. Registering: the address is public before the account

An account's address comes from its label, and the label is public as soon as anyone knows the owner's key or a
wallet that enrolls to it. Nothing on chain ties the label to the roots first registered under it, so whoever
registers it first chooses the keys. A watcher who sees a register fail, or an enrollment sent with its own register
inside, can register the label first with keys of their own; anything the owner then deposits, enrolls or hands a
program to goes to an account the owner cannot open.

The clients check before they use an account (23 December 2026): the CLI (`init`, `enroll`, every command that reads
the account) and the desktop wallet (`frccr_engine::enroll`) read it back and refuse it unless each track holds the
root the owner's keys give for the account's epoch and that track's cell. The CLI records the recovery root it
registered so the check works while the recovery key is offline. On a refusal: do not fund the address; make new keys.

The on-chain fix comes with a later deployment (the one of 24 December does not include it): the vault address will also be derived from a hash of the first
main and recovery roots, so a register with other keys lands at a different address. That changes every address, so
it waits for a new program id or a migration path.
