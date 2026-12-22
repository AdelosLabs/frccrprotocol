# The recovery exposure fix on devnet and edgenet, 21 December 2026

A review found that a bare recovery reveal exposes its secret when it is sent, not when it is accepted: a recovery
veto refused while a claim was pending (6025) still published its credential, and `recovery_finish` then entered
recovery mode on that attempt, where the recovery track commits. Commit e91fef3: every way into recovery mode skips
the recovery attempt that was current (`machine::enter_recovery`, now in `recovery_finish` too), an accepted bare
recovery reveal needs two attempts after it (`machine::bare_spare`), and both wallets send one only when the finalized
view agreed by every provider shows main mode, no claim pending and an attempt to spare.

Built in solanafoundation/solana-verifiable-build:4.4.2 from commit e91fef3, sBPF v3, executable hash
87d544b960063195d81f68a30a35be57f9696b63f97d57e5b1847f3ab490d7cf. The upgrader is unchanged (7ecfe236...).

- Devnet: program 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe extended by 10,240 bytes, then upgraded through the
  upgrader: approved in a reveal by frccr-self in 8.1 s, executed 10.0 s from the start, buffer
  5fP1KKyvnYHQbnFdufnujDsKvFWpUGnDw2RiesFGR3hd, record BgAQeWdpPqHhDRrMBu9QE3UzEjXj2KePpVjwFtyATe6. The IDL was
  republished (authority handed to the hub key for the write, then returned to the record) and read back identical.
- Edgenet: extended by 10,240 bytes and upgraded by its authority key in transaction
  1Jv33F6fMuAmsLHu63HUbcQd8o8PGszGReQDxE3PRGHDaZgZKtDKpZVyFaeidCxKfE2LBnmTpgNaAqAEQDYr65S.
- `solana-verify get-program-hash` returns 87d544b9... on both.

client/test/guard.mjs, blocks G2 and G3, after the upgrade: 10 of 10 on each cluster (run-g2-g3-devnet.log,
run-g2-g3-edgenet.log). G3d to G3f are the reviewer's flow: with a claim pending the wallet refuses to send a recovery
veto; one sent anyway is refused (6025) and has published its attempt; finishing the claim starts recovery mode two
attempts on, past the exposed one.

Locally, on both builds: the same 10 of 10, e2e S8, S8b and S9 6 of 6. Lean builds (`recovery_unexposed` with the
owner free to send in any main state; twins `twin_no_skip`, `twin_no_finish_skip`, `twin_one_spare`). Tamarin: base
verified, nine weakened designs attacked, `NO_FINISH_SKIP` among them (proofs/out). Kani:
`recovery_starts_past_every_exposed_attempt`, `claims_keep_a_spare`, `deaths_only_move_forward`,
`finish_waits_the_full_delay` verified.
