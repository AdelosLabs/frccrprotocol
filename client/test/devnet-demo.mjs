// FR-CCR on devnet with production parameters: register an account controlled only by a hash key, fund it, move
// lamports, and sign a Memo CPI through the account's PDA. Prints explorer links. The RPC key is never printed.
//   PAYER=~/.config/solana/id.json node test/devnet-demo.mjs
import fs from 'node:fs';
import os from 'node:os';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, address } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
const Impl = process.env.WALLET === 'wasm' ? (await loadCore(), WasmWallet) : Wallet;
import { getTransferSolInstruction } from './system.mjs';

const RPC = process.env.FRCCR_RPC;
if (!RPC) { console.error('set FRCCR_RPC to a devnet RPC URL'); process.exit(2); }
const rpc = createSolanaRpc(RPC);
const mask = (s) => String(s).split(key).join('***');
const payerPath = (process.env.PAYER || '~/.config/solana/id.json').replace('~', os.homedir());
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(payerPath, 'utf8'))));
const P = { cluster: sha256(new TextEncoder().encode('solana-devnet')), a_log2: 16, m: 8, dcom: Number(process.env.DCOM || 8), drev: 150, d0: 1_000_000, g: 256, cap: 10 };
const link = (s) => `https://explorer.solana.com/tx/${s}?cluster=devnet`;

const mainKey = new Uint8Array(randomBytes(48)), recKey = new Uint8Array(randomBytes(48));
const w = new Impl({ key: mainKey, params: P, rpc: RPC, finalRpcs: [RPC], payer, txVersion: 1 });
const rec = new Impl({ key: recKey, labelKey: mainKey, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer });
console.log(`wallet: ${Impl.name}; building the first cell trees (2^16 attempts each)...`);
const tb = Date.now();
const r0 = w.root(0, 0); w.root(0, 1); w.root(0, 2);
console.log(`trees built in ${((Date.now() - tb) / 1000).toFixed(1)} s`);
const vault = await w.vault();
const reg = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, r0, rec.root(0, 0)),
  getTransferSolInstruction({ source: payer, destination: vault, amount: 50_000_000n })]);
if (!reg.ok) { console.log('register failed', mask(reg.err)); process.exit(1); }
console.log('account', vault, `https://explorer.solana.com/address/${vault}?cluster=devnet`);
console.log('register', link(reg.sig));

const to = (await generateKeyPairSigner()).address;
let t = Date.now();
const POLL = { pollMs: Number(process.env.POLL || 800) };
const r1 = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } }, POLL);
console.log(`transfer ${r1.done ? 'final' : 'NOT DONE'} in ${((Date.now() - t) / 1000).toFixed(1)} s`, r1.log.join('>'), mask(w.lastRevealErr || ''));
const memo = address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
t = Date.now();
const r2 = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'invoke', program: F.addrBytes(memo), programAddress: memo,
  metas: [{ pubkey: F.addrBytes(vault), address: vault, isSigner: true, isWritable: false }], data: new TextEncoder().encode('FR-CCR: signed by a hash-only account') } }, POLL);
console.log(`memo CPI ${r2.done ? 'final' : 'NOT DONE'} in ${((Date.now() - t) / 1000).toFixed(1)} s`, mask(w.lastRevealErr || ''));
const sigs = (await rpc.getSignaturesForAddress(vault, { commitment: 'finalized' }).send()).map((s) => s.signature).reverse();
for (const sig of sigs) {
  const tx = await rpc.getTransaction(sig, { commitment: 'finalized', encoding: 'base64', maxSupportedTransactionVersion: 1 }).send();
  const logs = tx.meta.logMessages.join(' ');
  const kind = /Instruction: Register/.test(logs) ? 'register' : /Instruction: Commit/.test(logs) ? 'commit' : /Instruction: Reveal/.test(logs) ? 'reveal' : 'other';
  console.log(`${kind.padEnd(8)} ${String(tx.meta.computeUnitsConsumed).padStart(6)} CU ${String(Buffer.from(tx.transaction[0], 'base64').length).padStart(5)} B  ${link(sig)}`);
}
