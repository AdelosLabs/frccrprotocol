// Where a payment's time goes. Registers one account, then makes RUNS transfers and prints, for each, when the
// wallet first saw each state: committed, waiting (window open, then closing), revealed, done (final).
//   FRCCR_RPC=<rpc> PAYER=~/.config/solana/id.json RUNS=5 POLL=800 DCOM=8 node test/timeline.mjs
import fs from 'node:fs';
import os from 'node:os';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';

const RPC = process.env.FRCCR_RPC;
if (!RPC) { console.error('set FRCCR_RPC'); process.exit(2); }
const rpc = createSolanaRpc(RPC);
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync((process.env.PAYER || '~/.config/solana/id.json').replace('~', os.homedir()), 'utf8'))));
const RUNS = Number(process.env.RUNS || 5), POLL = Number(process.env.POLL || 800);
const P = { cluster: sha256(new TextEncoder().encode(process.env.CLUSTER || 'solana-devnet')), a_log2: Number(process.env.A_LOG2 || 10),
            m: 8, dcom: Number(process.env.DCOM || 8), drev: 150, d0: 1_000_000, g: 256, cap: 10 };
const key = new Uint8Array(randomBytes(64));
const w = new Wallet({ key, params: P, rpc: RPC, finalRpcs: [RPC], payer, txVersion: Number(process.env.TXV || 1), ws: process.env.FRCCR_WS });
const rec = new Wallet({ key: new Uint8Array(randomBytes(64)), labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer });
const vault = await w.vault();
const reg = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, w.root(0, 0), rec.root(0, 0)),
  getTransferSolInstruction({ source: payer, destination: vault, amount: 60_000_000n })], { version: 1 });
if (!reg.ok) { console.error('register failed', String(reg.err).slice(0, 200)); process.exit(1); }
for (let k = 0; k < 6; k++) w.root(0, k);
const to = (await generateKeyPairSigner()).address;
const rows = [];
for (let n = 0; n < RUNS; n++) {
  const r = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } }, { pollMs: POLL, timeoutMs: Number(process.env.TIMEOUT || 240000) });
  if (!r.done) console.log('reveal error:', String(w.lastRevealErr ?? 'none').slice(0, 400), '| commit errors:', (w.commitErrs ?? []).slice(-1).join('').slice(0, 200), '| errors:', (w.errors ?? []).slice(-2).join(' / ').slice(0, 300));
  const at = (s) => w.timeline.find((x) => x.s === s)?.ms ?? null;
  rows.push({ done: r.done, committed: at('committed'), revealed: at('revealed'), final: at('done') });
  console.log(`run ${n}: ${r.done ? 'final' : 'NOT DONE'}  committed ${at('committed')} ms  revealed ${at('revealed')} ms  final ${at('done')} ms   ${w.timeline.map((x) => `${x.s}@${x.ms}`).join(' ')}`);
}
const ok = rows.filter((r) => r.done && r.committed !== null && r.revealed !== null);
const med = (xs) => { const s = [...xs].sort((a, b) => a - b); return s[Math.floor(s.length / 2)]; };
if (ok.length) console.log(`median of ${ok.length} (dcom ${P.dcom}, poll ${POLL} ms): commit landed ${med(ok.map((r) => r.committed))} ms, window to reveal ${med(ok.map((r) => r.revealed - r.committed))} ms, reveal to final ${med(ok.map((r) => r.final - r.revealed))} ms, total ${med(ok.map((r) => r.final))} ms`);
process.exit(0); // the subscription socket would keep the process alive
