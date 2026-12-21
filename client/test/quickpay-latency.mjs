// How long a hash-only quick payment takes: one account, a Winternitz session, then RUNS payments, each timed from
// the press to confirmed and to finalized.
//   FRCCR_RPC=<rpc> CLUSTER=solana-devnet PAYER=~/.config/solana/id.json RUNS=7 node test/quickpay-latency.mjs
import fs from 'node:fs';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
const RPC = process.env.FRCCR_RPC, rpc = createSolanaRpc(RPC), RUNS = Number(process.env.RUNS || 7);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const P = { cluster: sha256(new TextEncoder().encode(process.env.CLUSTER || 'solana-devnet')), a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.PAYER, 'utf8'))));
const mainKey = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
const mk = (o) => new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, ...o });
const main = mk({ key: mainKey }), rec = mk({ key: recKey, labelKey: mainKey, track: F.TRACK_RECOVERY });
const vault = await main.vault();
let r = await send(rpc, payer, [F.ixRegister(vault, payer, main.lbl, P, main.root(0, 0), rec.root(0, 0)),
  getTransferSolInstruction({ source: payer, destination: vault, amount: 100_000_000n })]);
if (!r.ok) throw new Error('register ' + r.err);
const L = await main.latest(); const i0 = Number(L.v.main.i), epoch = L.v.epoch;
const seed = F.wotsSeed(mainKey, main.lbl, epoch, 0, i0); const tree = F.wotsTree(seed, main.lbl, epoch);
const g = await main.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'session_grant_wots', root: F.wotsRoot(tree), expiresSlot: BigInt(L.slot) + 1_000_000n, cap: 50_000_000n } });
if (!g.done) throw new Error('grant failed');
const { value } = await rpc.getAccountInfo(vault, { commitment: 'confirmed', encoding: 'base64' }).send();
const s = F.decodeVault(Buffer.from(value.data[0], 'base64'));
const to = (await generateKeyPairSigner()).address;
const conf = [], fin = [];
for (let n = 0; n < RUNS; n++) {
  const seq = s.session.seq + BigInt(n), leaf = Number(seq - s.guard.wotsBase), lam = 1_000_000n;
  const t0 = Date.now();
  const m = F.wotsMsg(F.addrBytes(F.PROGRAM), main.lbl, epoch, seq, F.addrBytes(to), lam);
  r = await send(rpc, payer, [F.ixSessionTransferWots(vault, to, lam, seq, F.wotsSign(seed, main.lbl, epoch, leaf, m), F.wotsPath(tree, leaf))], { version: 1, cu: 300_000 });
  const c = Date.now() - t0;
  if (!r.ok) { console.log(`run ${n}: failed ${String(r.err).slice(0, 120)}`); continue; }
  for (;;) { const st = (await rpc.getSignatureStatuses([r.sig]).send()).value[0]; if (st?.confirmationStatus === 'finalized') break; await sleep(150); }
  const f = Date.now() - t0; conf.push(c); fin.push(f);
  console.log(`run ${n}: confirmed ${c} ms, finalized ${f} ms  ${r.sig}`);
}
const med = (a) => a.slice().sort((x, y) => x - y)[Math.floor(a.length / 2)];
console.log(`median of ${conf.length}: confirmed ${med(conf)} ms, finalized ${med(fin)} ms`);
process.exit(0);
