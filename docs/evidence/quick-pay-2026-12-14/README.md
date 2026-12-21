# Quick pay on devnet, 14 December 2026 (UTC)

Tern turned on Quick pay for FR-CCR account rAfZvAVobpNHRBxo3ZnzoXzemckydv1UeUuZHATNixx (limit 0.01 SOL, 1 day),
paid 0.001 SOL through it, and turned it off.

- Turn on: a Falcon-512 session key granted through the hash-only key (commit, then reveal), 10.6 s in the release
  build, 2.9 s of it an update the old devnet program ignores.
- Pay: one version 1 transaction, verified by Falcon-512 in the program, 228,349 compute units. The check screen was
  captured at 23:57:43 and the transaction is in the block of 23:57:45, so about 2 seconds from the press.
  3D3Q2Yh4RYiXQ6MrthpbQcCtc8JKuFQGDqbc8ocfDz3ceGsfw9viCmbXtttU9ZbN9VM2XU5M4Sn3a5t8WwUnabnw
  The account went down 1,000,000 lamports; the recipient, which is also the fee payer, up 995,000.
- Turn off: a session revoke through the hash-only key, 10.3 s.

Screenshots are the app windows as captured at the time, in order.
