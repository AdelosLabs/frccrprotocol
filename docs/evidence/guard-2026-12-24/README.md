# The guard on devnet and edgenet after the 24 December deployment

Both clusters run the verifiable build of commit afbef9f (executable hash
e7a819cf66a9dfd3d62b783f49944ce680fd4111d025823585aaf8c40636c279; see docs/GUARD.md for the transactions).
client/test/guard.mjs then ran against each, with accounts carrying the local test tag (30-slot recovery wait, which the
heir tests need).

Edgenet was reset after 22 December; its transactions before 24 December no longer resolve. Devnet's still do, and the 24 December runs are the current edgenet evidence.

- Edgenet: one run of every block, 51 of 51 checks (run-edgenet.log).
- Devnet: one run of every block, 51 of 51 checks (run-devnet-clean.log), on 24 December with each test account funded
  with 0.25 SOL. The checks compare balance changes, so the funding level does not change a result; below about 0.12 SOL
  G1 cannot pay out its 0.11 SOL and stay rent-exempt.
- Earlier devnet runs the same day, kept for the record: 51 of 51 over three runs. The first run passed G1 to G6, 28 of 28, then stopped when the test payer ran out of
  devnet SOL (run-devnet.log). After a refill, G7 to G13 passed 20 of 23 (run-devnet-g7-g13.log). The three misses, all in
  G12, were the test's fault, not the program's: it funded every token account with mainnet's rent (2,039,280 lamports),
  devnet now charges 754,475, and a wrapped SOL account counts the excess as its balance, so the recipient started at
  1,284,805 instead of 0. It held 6,284,805 after the payment, exactly 5,000,000 more. The test now asks the cluster for
  its rent, and G12 passed 5 of 5 on devnet (run-devnet-g12-rent-fix.log) and on edgenet.
