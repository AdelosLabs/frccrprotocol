// Regression: two sends of the same instructions inside the blockhash reuse window are two transactions. Before the
// fix the second reused the blockhash, had the first one's bytes and signature, and reported its success: a repeated
// payment would have executed once and been reported twice.
import fs from 'node:fs';
import os from 'node:os';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner } from '@solana/kit';
import { send } from '../wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';
const rpc = createSolanaRpc(process.env.FRCCR_RPC);
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(os.homedir() + '/.config/solana/id.json', 'utf8'))));
const to = (await generateKeyPairSigner()).address;
const ix = () => getTransferSolInstruction({ source: payer, destination: to, amount: 1_000_000n });
const a = await send(rpc, payer, [ix()], { version: 1 });
const b = await send(rpc, payer, [ix()], { version: 1 });
const bal = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value;
const ok = a.ok && b.ok && a.sig !== b.sig && bal === 2_000_000n;
console.log(`${ok ? 'PASS' : 'FAIL'}  the same payment sent twice is two transactions (${a.sig === b.sig ? 'same' : 'different'} signatures, recipient holds ${bal})`);
process.exit(ok ? 0 : 1);
