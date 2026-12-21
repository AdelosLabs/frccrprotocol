# The account pays its payer back, 15 December 2026 (devnet)

Tern sent 0.001 SOL from rAfZvAVobpNHRBxo3ZnzoXzemckydv1UeUuZHATNixx to a new address (mokAxkDtnRDTgJnBm3YSN2cuM77ARmJR3ntCx69Ruoi) with
reimbursement on: the reveal carried a Tip back to the fee payer for the window's deposits (15 x 0.001 SOL) and the
two base fees. Balances in lamports, read at confirmed before and after:

| | before | after | change |
|---|---|---|---|
| account | 332,399,000 | 331,389,000 | -1,010,000 (the payment and 10,000 of fees) |
| fee payer | 5,108,302,289 | 5,108,297,289 | -5,000 (the layout update the old devnet program asks for on every action; none after its upgrade) |
| recipient | 0 | 1,000,000 | +1,000,000 |

Before the change, the payer was out about 15,000,000 lamports for the same send. Time from press to done: 10.2 s.
