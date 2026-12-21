// Measures the on-chain cost of checking a revealed Ed25519 seed against its address (programs/seedcheck, localnet
// only). Run with the validator started as EXTRA_ARGS="--bpf-program <id> target/seedcheck/deploy/frccr_seedcheck.so".
import { createSolanaRpc, address, generateKeyPairSigner } from '@solana/kit';
import { randomBytes, createPrivateKey, createPublicKey } from 'node:crypto';
import { send } from '../wallet.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999', rpc = createSolanaRpc(RPC);
const PROGRAM = address(process.env.SEEDCHECK);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const payer = await generateKeyPairSigner();
await rpc.requestAirdrop(payer.address, 2_000_000_000n).send();
while ((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);

// an Ed25519 key pair from a random 32-byte seed, through Node's own Ed25519 (PKCS#8 wraps the raw seed)
const pair = () => {
  const seed = randomBytes(32);
  const der = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]);
  const pub = createPublicKey(createPrivateKey({ key: der, format: 'der', type: 'pkcs8' })).export({ format: 'der', type: 'spki' }).subarray(-32);
  return { seed, pub };
};
const run = async (data) => {
  const r = await send(rpc, payer, [{ programAddress: PROGRAM, accounts: [], data }], { cu: 1_400_000 });
  if (!r.ok) return { ok: false, err: r.err };
  const tx = await rpc.getTransaction(r.sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 }).send();
  return { ok: true, cu: Number(tx.meta.computeUnitsConsumed), size: data.length };
};

let fail = 0;
const cus = [];
for (let i = 0; i < 5; i++) {
  const { seed, pub } = pair();
  const r = await run(Uint8Array.from(Buffer.concat([seed, pub])));
  if (!r.ok) { fail++; console.log('FAIL a true seed was refused', r.err); } else cus.push(r.cu);
}
console.log(`${cus.length === 5 ? 'PASS' : 'FAIL'} a true seed is accepted: ${cus.length}/5, compute units ${cus.join(', ')}`);
const { seed, pub } = pair(), other = pair();
const wrong = await run(Uint8Array.from(Buffer.concat([other.seed, pub])));
console.log(`${wrong.ok ? 'FAIL' : 'PASS'} another seed for this address is refused ${wrong.err || ''}`);
if (wrong.ok) fail++;
console.log(fail ? `${fail} FAILED` : `all passed; mean ${Math.round(cus.reduce((a, b) => a + b, 0) / cus.length)} CU per check (instruction total, including the program's entry)`);
process.exit(fail ? 1 : 0);
