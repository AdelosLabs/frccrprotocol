// FR-CCR quickstart: make a hash-only account on devnet, fund it, and send a payment out of it.
//
//   npm install @adeloslabs/frccr
//   FRCCR_RPC=https://your-devnet-rpc PAYER=~/.config/solana/id.json node quickstart.mjs
//
// The payer (any funded devnet keypair) pays fees and the attempt deposits. It holds no authority over the account:
// only the 64-byte main key can move the money, through commit, wait for finality, reveal.
import fs from 'node:fs';
import os from 'node:os';
import { randomBytes } from 'node:crypto';
import { createSolanaRpc, createKeyPairSignerFromBytes, getAddressEncoder } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import * as F from '@adeloslabs/frccr';
import { send } from '@adeloslabs/frccr/wallet';
import { loadCore, WasmWallet } from '@adeloslabs/frccr/wasm-wallet';

const rpcUrl = process.env.FRCCR_RPC;
if (!rpcUrl) throw new Error('Set FRCCR_RPC to a devnet RPC URL.');
const payerFile = (process.env.PAYER || '~/.config/solana/id.json').replace(/^~/, os.homedir());
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(payerFile, 'utf8'))));
const rpc = createSolanaRpc(rpcUrl);

// 1. Keys. A real wallet keeps the main key on the device and the recovery key offline.
const main = new Uint8Array(randomBytes(64)), recovery = new Uint8Array(randomBytes(64));

// 2. Parameters, fixed at registration: the banded tree (attempt 0 is one node from the root), 2^16 attempts per cell,
//    a 4-slot commit window and 0.001 SOL deposits doubling every 256 attempts.
const params = { cluster: sha256(new TextEncoder().encode('solana-devnet')), a_log2: F.SHAPE_BANDED | 16, m: 8,
  dcom: 4, drev: 150, d0: 1_000_000, g: 256, cap: 10 };

await loadCore();
const wallet = new WasmWallet({ key: main, params, rpc: rpcUrl, payer });
const rec = new WasmWallet({ key: recovery, labelKey: main, track: F.TRACK_RECOVERY, params, rpc: rpcUrl, payer });
const vault = await wallet.vault();
console.log('account', vault);

// 3. Register: the program stores both roots and the parameters.
let r = await send(rpc, payer, [F.ixRegister(vault, payer, wallet.lbl, params, wallet.root(0, 0), rec.root(0, 0))]);
if (!r.ok) throw new Error('register failed: ' + r.err);

// 4. Fund it like any address (here from the payer, 0.05 SOL).
const { getTransferSolInstruction } = await import('@solana-program/system').catch(() => ({}));
const fund = getTransferSolInstruction
  ? getTransferSolInstruction({ source: payer, destination: vault, amount: 50_000_000n })
  : { programAddress: F.SYSTEM, accounts: [{ address: payer.address, role: 3, signer: payer }, { address: vault, role: 1 }],
      data: F.cat(Uint8Array.of(2, 0, 0, 0), new Uint8Array(new BigUint64Array([50_000_000n]).buffer)) };
r = await send(rpc, payer, [fund]);
if (!r.ok) throw new Error('funding failed: ' + r.err);

// 5. Pay 0.01 SOL out of it, back to the payer. One request id per payment: it never executes twice.
const to = Uint8Array.from(getAddressEncoder().encode(payer.address));
const t0 = Date.now();
const out = await wallet.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to, lamports: 10_000_000n } });
console.log(out.done ? `paid, final in ${((Date.now() - t0) / 1000).toFixed(1)} s` : 'not final yet', out.log.join(' > '));
if (!out.done) console.log('last reveal error:', wallet.lastRevealErr ?? 'none', '; last error:', wallet.lastError ?? 'none');

// 6. Read the account back.
const acc = await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'finalized' }).send();
if (!acc.value) throw new Error('the account is not finalized yet; read it again in a few seconds');
const v = F.decodeVault(Buffer.from(acc.value.data[0], 'base64'));
console.log('balance', Number(acc.value.lamports) / 1e9, 'SOL; main track at cell', v.main.i, 'attempt', v.main.j, '; banded', F.banded(v.params));
