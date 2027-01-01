// One quantum-strict transfer on devnet, timed (docs/QUANTUM-STRICT.md). Needs Afterglow's checkpoint to be moving.
//   FRCCR_RPC=<devnet URL> PAYER=~/.config/solana/id.json node test/devnet-strict.mjs
// Prints one JSON line: the close, the checkpoint slot the wallet released on, where the reveal landed, and times.
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import * as F from '../frccr.mjs';
import { Wallet, send, errCode, AFTERGLOW } from '../wallet.mjs';

const RPC = process.env.FRCCR_RPC;
if (!RPC) throw new Error('set FRCCR_RPC');
const rpc = createSolanaRpc(RPC);
const mask = (s) => String(s).replace(/api-key=[^&" ]*/g, 'api-key=***');
const P = { cluster: sha256(new TextEncoder().encode('solana-devnet')), a_log2: 2 | F.SHAPE_STRICT, m: 2, dcom: 8, drev: 192, d0: 10_000, g: 64, cap: 3 };

async function main() {
  const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(readFileSync(process.env.PAYER, 'utf8'))));
  const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
  const w = new Wallet({ key, params: P, rpc: RPC, finalRpcs: [RPC], payer });
  const rec = new Wallet({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, finalRpcs: [RPC], payer });
  // PLANTED=1: a local rehearsal against scripts/strict-test.sh's planted checkpoint, whose genesis is zero
  if (process.env.PLANTED) w.genesis = async () => new Uint8Array(32);
  const vault = await w.vault();
  const r0 = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, w.root(0, 0), rec.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: 20_000_000n })], { version: 0 });
  if (!r0.ok) throw new Error('register failed: ' + mask(r0.err));

  // note the checkpoint the wallet saw when it released (its finalized read carries it)
  let seen = null;
  const fin = w.finalized.bind(w);
  w.finalized = async (...a) => { const z = await fin(...a); if (z && z.pq !== null && z.pq !== undefined) seen = z.pq; return z; };
  w.revealErrs = [];
  const to = (await generateKeyPairSigner()).address;
  const t0 = Date.now();
  const r = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } }, { timeoutMs: 600_000 });
  const ms = Date.now() - t0;
  const sigs = (await rpc.getSignaturesForAddress(vault, { limit: 20, commitment: 'confirmed' }).send()).filter((x) => !x.err);
  const landed = sigs.length ? Number(sigs[0].slot) : null, commit = sigs.length > 1 ? Number(sigs[1].slot) : null;
  const got = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value;
  console.log(JSON.stringify({ at: new Date().toISOString(), vault, done: r.done && got === 1_000_000n, commit, close: commit === null ? null : commit + P.dcom,
    checkpoint: seen, landed, afterClose: landed !== null && commit !== null ? landed - commit - P.dcom : null, ms,
    errors: [...new Set(w.revealErrs.map((e) => errCode({ err: e }) ?? 'other'))], log: r.log.join('>') }, (k, v) => (typeof v === 'bigint' ? Number(v) : v)));
  process.exit(r.done ? 0 : 1);
}
main().catch((e) => { console.error(mask(e?.stack || e)); process.exit(1); });
