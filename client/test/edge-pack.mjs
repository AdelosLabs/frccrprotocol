// Packing on edgenet: one ML-DSA-44 fee payer carries K accounts' commits in one v2 transaction and their
// K reveals in another. Measures bytes and compute per payment.   K=3 node test/edge-pack.mjs
import { createSolanaRpc, generateKeyPairSigner, createTypedSigner, ML_DSA_44_SIGNATURE_SCHEME } from '@solana/kit';
import { ml_dsa44 } from '@noble/post-quantum/ml-dsa.js';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';

const RPC = process.env.RPC || 'https://edgenet.solana.com', K = Number(process.env.K || 3);
const rpc = createSolanaRpc(RPC);
const kp = ml_dsa44.keygen(new Uint8Array(randomBytes(32)));
const payer = await createTypedSigner({ publicKey: kp.publicKey, scheme: ML_DSA_44_SIGNATURE_SCHEME,
  sign: (msg, context) => ml_dsa44.sign(Uint8Array.from(msg), kp.secretKey, { context: Uint8Array.from(context) }) });
const air = await rpc.requestAirdrop(payer.address, 5_000_000_000n).send();
for (let k = 0; k < 60; k++) { const { value: [st] } = await rpc.getSignatureStatuses([air]).send(); if (st?.confirmationStatus) break; await new Promise((r) => setTimeout(r, 500)); }
const P = { cluster: sha256(new TextEncoder().encode('solana-edgenet')), a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 };
const size = async (sig) => { for (let k = 0; k < 20; k++) { const tx = await rpc.getTransaction(sig, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 2 }).send(); if (tx) return [Buffer.from(tx.transaction[0], 'base64').length, Number(tx.meta.computeUnitsConsumed)]; await new Promise((r) => setTimeout(r, 500)); } return [0, 0]; };

const W = [];
for (let n = 0; n < K; n++) {
  const w = new Wallet({ key: new Uint8Array(randomBytes(64)), params: P, rpc: RPC, finalRpcs: [RPC], payer, txVersion: 2 });
  const rec = new Wallet({ key: new Uint8Array(randomBytes(64)), labelKey: w.key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer });
  const v = await w.vault();
  const r = await send(rpc, payer, [F.ixRegister(v, payer, w.lbl, P, w.root(0, 0), rec.root(0, 0)), getTransferSolInstruction({ source: payer, destination: v, amount: 20_000_000n })], { version: 2 });
  if (!r.ok) { console.log('register failed', r.err); process.exit(1); }
  W.push(w);
}
console.log(K, 'accounts registered');
// K reveals, captured instead of sent; each wallet commits by itself (its commit is one ix in its own tx)
const held = new Array(K).fill(null);
const to = (await generateKeyPairSigner()).address;
const reqs = W.map(() => ({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } }));
W.forEach((w, n) => { w.onReveal = (ix) => { held[n] = ix; return false; }; });
// one packed commit transaction: each account's real commitment, built the way step() builds it
const t0 = Date.now();
const commitIxs = [];
for (const [n, w] of W.entries()) {
  const L = await w.latest(), v = await w.vault(), T = F.project(L.v, L.slot);
  w.watch(T);
  const i = Number(T.cur.i), j = T.cur.j, c = F.commitment(w.ctx(T.epoch, i, j), w.action(T, i, reqs[n]), F.secret(w.key, w.ctx(T.epoch, i, j)));
  commitIxs.push(F.ixCommit(v, payer, F.TRACK_MAIN, i, j, c));
}
const pc = await send(rpc, payer, commitIxs, { version: 2, cu: 60_000 * K });
if (!pc.ok) { console.log('packed commit failed', pc.err); process.exit(1); }
const [cb, ccu] = await size(pc.sig);
console.log(`packed commit: ${K} commits in one tx, ${cb} B, ${ccu} CU`);
// each wallet now waits for finality and produces its reveal (held, not sent)
await Promise.all(W.map(async (w, n) => { for (let k = 0; k < 300 && !held[n]; k++) { await w.step(reqs[n]); await new Promise((r) => setTimeout(r, 800)); } }));
if (held.some((x) => !x)) { console.log('not every reveal was produced', held.map(Boolean)); process.exit(1); }
const pr = await send(rpc, payer, held, { version: 2, cu: 120_000 * K });
if (!pr.ok) { console.log('packed reveal failed', pr.err); process.exit(1); }
const [rb, rcu] = await size(pr.sig);
console.log(`packed reveal: ${K} reveals in one tx, ${rb} B, ${rcu} CU; ${((Date.now() - t0) / 1000).toFixed(1)} s for all ${K}`);
console.log(`per payment: ${((cb + rb) / K).toFixed(0)} B, ${((ccu + rcu) / K).toFixed(0)} CU (one ML-DSA-44 signature shared by ${K} accounts per tx)`);
for (const w of W) { const L = await w.latest(); const T = F.project(L.v, L.slot); console.log(' ', await w.vault(), 'now at attempt i =', Number(T.cur.i)); }
