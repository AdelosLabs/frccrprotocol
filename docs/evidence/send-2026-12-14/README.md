# Send on devnet, 14 December 2026

Tern sent 0.001 SOL from FR-CCR account rAfZvAVobpNHRBxo3ZnzoXzemckydv1UeUuZHATNixx to
Hk3Eo6rZJSeSD1MMXmwyaVRFiSrrYMCq686Q3XzL6D44 (the developer fee payer, which is why it received 0.000995:
it also paid the 5,000-lamport fee).

- Pressed Send at 18:35:11 UTC; the reveal landed at 18:35:46 UTC, slot 533073555.
- Reveal transaction (version 1, 25,029 compute units):
  4XtL2NYMGG1HsXucT2FUsppCTevzVWpx6Z1tJPGwWjVdPbY43wav3vpxHn52Msd824sqGx4njpr7HkhfVKZ3uNiG
- Program: 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe (devnet)

The two attempts before it (18:22 and 18:28 UTC) failed, and they are part of the record: a reveal under a
2^16 tree is 1,427 to 1,471 bytes, above the 1,232-byte legacy limit, so every reveal was refused before
sending and the app said "Not sent. Nothing left your account". The engine now sends such a reveal as a
version 1 transaction. No money left the account; the commits of the first attempt are on chain in slots
533070322 to 533071129.

Screenshots are the app windows as captured at the time, in order.
