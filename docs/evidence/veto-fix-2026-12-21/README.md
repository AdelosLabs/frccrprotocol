# The veto fix on devnet and edgenet, 21 December 2026

Commit a4d5ffd (the everyday key vetoes with a committed `Veto` action; a bare veto is refused off the recovery
track, 6002, and while a claim is pending, 6025; entering recovery skips the recovery attempt a withheld bare reveal
could have exposed). Built in solanafoundation/solana-verifiable-build:4.4.2, sBPF v3, 335,016 bytes, executable
hash e08a1d96b4d4c64dad0a300c2c9dae0a08dc460d648f911120fc92e89cd8ed8a.

- Devnet: program 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe extended by 10,240 bytes (the loader now refuses a
  smaller extension), then upgraded through the upgrader: approved in a reveal by frccr-self in 8.4 s, executed
  10.3 s from the start, buffer 5uvGTebUTh9YGSJsKS5TmfuNpX8QmDumiBmNgih85Xop, record
  BgAQeWdpPqHhDRrMBu9QE3UzEjXj2KePpVjwFtyATe6. No ordinary key held the authority. `solana-verify get-program-hash`
  returns e08a1d96...
- Edgenet: extended by 10,240 bytes and upgraded by its authority key in transaction
  59XKqWSDf6ZtaS6RhzTXj6TP19wwHnewpQSSTVxu2JKzjFMpi1rK9eph2Cvb57WPomhXouMRHSj1nPPJVHoerUj6, slot 1,958,744. The dumped
  program hashes to e08a1d96...

client/test/guard.mjs, blocks G2 and G3, against edgenet after the upgrade: 8 of 8 (run-g2-g3-edgenet.log).
