// Where one send's time goes: blockhash, signing, the send call, then confirmation polling. Memo-sized transfers.
import fs from 'node:fs';
import os from 'node:os';
import { createSolanaRpc, createSolanaRpcSubscriptions, createKeyPairSignerFromBytes } from '@solana/kit';
import { send } from '../wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';
const rpc = createSolanaRpc(process.env.FRCCR_RPC);
const subs = process.env.FRCCR_WS ? createSolanaRpcSubscriptions(process.env.FRCCR_WS) : null;
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(os.homedir() + '/.config/solana/id.json', 'utf8'))));
for (let n = 0; n < Number(process.env.RUNS || 6); n++) {
  const trace = [];
  const r = await send(rpc, payer, [getTransferSolInstruction({ source: payer, destination: payer.address, amount: BigInt(n + 1) })], { version: 1, trace, subs });
  console.log(r.ok ? 'ok ' : `ERR ${String(r.err).slice(0, 120)}`, trace.map(([k, ms]) => `${k} ${ms}`).join(' | '));
}
process.exit(0); // the subscription socket would keep the process alive
