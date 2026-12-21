// Measure compute units and transaction sizes at production parameters (A = 2^16, 16-level paths, 384-bit values).
//   RPC=http://127.0.0.1:8999 node test/measure.mjs
import { createSolanaRpc, generateKeyPairSigner, lamports, getBase58Encoder } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';

const bs58 = { decode: (x) => getBase58Encoder().encode(x) };
const DISC = { d37c430fd3c2b2f0: 'register', df8c8ea5e5d09c4a: 'commit', '09233bbea7f94c73': 'reveal' };

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const aLog2 = Number(process.env.A_LOG2 || 16);
// BANDED=1 measures the banded tree (docs/SKEWED-TREE.md): same attempt count, attempt 0 one node deep
const shape = process.env.BANDED === '1' ? F.SHAPE_BANDED : 0;
const P = { cluster: sha256(new TextEncoder().encode('solana-localnet')), a_log2: shape | aLog2, m: 8, dcom: 6, drev: 90, d0: 1_000_000, g: 256, cap: 10 };

const payer = await generateKeyPairSigner();
await rpc.requestAirdrop(payer.address, lamports(10_000_000_000n)).send();
while ((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);

const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
const w = new Wallet({ key, params: P, rpc: RPC, finalRpcs: [RPC], payer, txVersion: Number(process.env.TXV || 0) });
const rec = new Wallet({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer });
let t = Date.now(); const r0 = w.root(0, 0); w.root(0, 1); const treeMs = (Date.now() - t) / 2;
const vault = await w.vault();
const reg = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, r0, rec.root(0, 0)),
  getTransferSolInstruction({ source: payer, destination: vault, amount: 1_000_000_000n })]);
if (!reg.ok) throw new Error(reg.err);
// BATCH=n measures n transfers to n fresh accounts under one commit and one reveal
const nBatch = Number(process.env.BATCH || 0);
const transfer = async () => { const to = (await generateKeyPairSigner()).address; return { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n }; };
const inner = nBatch ? { type: 'batch', items: await Promise.all(Array.from({ length: nBatch }, transfer)) } : await transfer();
// SOLO=1 wraps the action in `solo`: the reveal must be the only instruction besides compute budget
const kind = process.env.SOLO ? { type: 'solo', inner } : inner;
t = Date.now();
// PIPELINE=1 runs a second transfer whose commitment rides in the first reveal's transaction
const second = process.env.PIPELINE ? { requestId: new Uint8Array(randomBytes(16)), kind: await transfer() } : null;
const r = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind }, { next: second ?? undefined });
if (second && r.done && !(await w.run(second)).done) { console.log('second request did not complete', w.lastRevealErr); process.exit(1); }
const e2eMs = Date.now() - t;
if (!r.done) { console.log('did not complete', r.log, w.lastRevealErr); process.exit(1); }
const sigs = (await rpc.getSignaturesForAddress(vault, { commitment: 'confirmed' }).send()).map((s) => s.signature).reverse();
for (const sig of sigs) {
  const tx = await rpc.getTransaction(sig, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 1 }).send();
  const bytes = Buffer.from(tx.transaction[0], 'base64').length;
  // classify by the instruction's discriminator, not by log text, so the Anchor and Pinocchio builds are read alike
  const js = await rpc.getTransaction(sig, { commitment: 'confirmed', encoding: 'json', maxSupportedTransactionVersion: 1 }).send();
  const keys = js.transaction.message.accountKeys;
  const ix = js.transaction.message.instructions.find((i) => keys[i.programIdIndex] === F.PROGRAM);
  const disc = ix ? Buffer.from(bs58.decode(ix.data).slice(0, 8)).toString('hex') : '';
  const kind = DISC[disc] || 'other';
  if (process.env.LOGS && kind === 'reveal') console.log(tx.meta.logMessages.join('\n'));
  console.log(`${kind.padEnd(8)} ${String(tx.meta.computeUnitsConsumed).padStart(7)} CU  ${String(bytes).padStart(5)} bytes  fee ${tx.meta.fee}`);
}
console.log(`A = 2^${aLog2}: wallet builds one cell tree in ${treeMs.toFixed(0)} ms (Node, JS SHA-256); request to final ${(e2eMs / 1000).toFixed(1)} s`);
