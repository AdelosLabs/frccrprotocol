// FR-CCR on Solana edgenet with v2 transactions (SIMD-0759): the fee payer is an ML-DSA-44 typed signer,
// so no ed25519 key signs anything. A hash-only account registers, moves lamports and signs a Memo CPI.
//   node test/edge-demo.mjs
import { createSolanaRpc, generateKeyPairSigner, address, createTypedSigner, ML_DSA_44_SIGNATURE_SCHEME } from '@solana/kit';
import { ml_dsa44 } from '@noble/post-quantum/ml-dsa.js';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';

const RPC = process.env.RPC || 'https://edgenet.solana.com';
const rpc = createSolanaRpc(RPC);
const kp = ml_dsa44.keygen(new Uint8Array(randomBytes(32)));
const payer = await createTypedSigner({ publicKey: kp.publicKey, scheme: ML_DSA_44_SIGNATURE_SCHEME,
  sign: (msg, context) => ml_dsa44.sign(Uint8Array.from(msg), kp.secretKey, { context: Uint8Array.from(context) }) });
console.log('ML-DSA-44 fee payer', payer.address);
const air = await rpc.requestAirdrop(payer.address, 5_000_000_000n).send();
for (let k = 0; k < 60; k++) { const { value: [st] } = await rpc.getSignatureStatuses([air]).send(); if (st?.confirmationStatus) break; await new Promise((r) => setTimeout(r, 500)); }
console.log('funded', Number((await rpc.getBalance(payer.address).send()).value) / 1e9, 'SOL');

const P = { cluster: sha256(new TextEncoder().encode('solana-edgenet')), a_log2: 16, m: 8, dcom: Number(process.env.DCOM || 8), drev: 150, d0: 1_000_000, g: 256, cap: 10 };
const mainKey = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
const w = new Wallet({ key: mainKey, params: P, rpc: RPC, finalRpcs: [RPC], payer, txVersion: 2 });
const rec = new Wallet({ key: recKey, labelKey: mainKey, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer });
const r0 = w.root(0, 0); w.root(0, 1); w.root(0, 2);
const vault = await w.vault();
const reg = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, r0, rec.root(0, 0)),
  getTransferSolInstruction({ source: payer, destination: vault, amount: 50_000_000n })], { version: 2 });
if (!reg.ok) { console.log('register failed', reg.err); process.exit(1); }
console.log('account', vault, 'register', reg.sig);

const to = (await generateKeyPairSigner()).address;
let t = Date.now();
const r1 = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } }, { pollMs: 800 });
console.log(`transfer ${r1.done ? 'final' : 'NOT DONE'} in ${((Date.now() - t) / 1000).toFixed(1)} s`, r1.log.join('>'), w.lastRevealErr || '');
const memo = address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
t = Date.now();
const r2 = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'invoke', program: F.addrBytes(memo), programAddress: memo,
  metas: [{ pubkey: F.addrBytes(vault), address: vault, isSigner: true, isWritable: false }], data: new TextEncoder().encode('FR-CCR on edgenet: hash-only account, ML-DSA-44 fee payer') } }, { pollMs: 800 });
console.log(`memo CPI ${r2.done ? 'final' : 'NOT DONE'} in ${((Date.now() - t) / 1000).toFixed(1)} s`, w.lastRevealErr || '');
const sigs = (await rpc.getSignaturesForAddress(vault, { commitment: 'confirmed' }).send()).map((s) => s.signature).reverse();
for (const sig of sigs) {
  const tx = await rpc.getTransaction(sig, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 2 }).send();
  const logs = (tx?.meta?.logMessages || []).join(' ');
  const kind = /Instruction: Register/.test(logs) ? 'register' : /Instruction: Commit/.test(logs) ? 'commit' : /Instruction: Reveal/.test(logs) ? 'reveal' : 'other';
  console.log(`${kind.padEnd(8)} ${String(tx?.meta?.computeUnitsConsumed).padStart(6)} CU ${String((tx ? Buffer.from(tx.transaction[0], 'base64').length : 0)).padStart(5)} B  v${tx?.version} ${sig}`);
}
