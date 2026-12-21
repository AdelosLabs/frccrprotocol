// Migration of a vault created before the Falcon session fields. Phase "prep" registers a vault and writes it out
// 9 bytes shorter (the old layout) as a validator account file; phase "check" runs on a validator preloaded with it.
import { createSolanaRpc, generateKeyPairSigner, lamports } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import fs from 'node:fs';
import * as F from '../frccr.mjs';
import { Wallet, send, errCode } from '../wallet.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const OUT = process.env.OUT;
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const P = { cluster: sha256(new TextEncoder().encode('solana-localnet')), a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };
const NEW = 8 + 32 + 1 + 55 + 4 + 1 + 120 + 8 + 1 + 48 * 8 + 16 * 32 + 1 + (32 + 8 + 8 + 8 + 1 + 8);
const OLD = NEW - 9;
async function funded(sol) {
  const s = await generateKeyPairSigner();
  await rpc.requestAirdrop(s.address, lamports(BigInt(sol * 1e9))).send();
  for (let k = 0; k < 60; k++) { if ((await rpc.getBalance(s.address, { commitment: 'confirmed' }).send()).value > 0n) return s; await sleep(300); }
  throw new Error('airdrop');
}
const info = async (a) => (await rpc.getAccountInfo(a, { commitment: 'confirmed', encoding: 'base64' }).send()).value;
let bad = 0;
const check = (n, ok, d = '') => { if (!ok) bad++; console.log(`${ok ? 'PASS' : 'FAIL'}  ${n}${d ? '  (' + d + ')' : ''}`); };

if (process.argv[2] === 'prep') {
  const payer = await funded(5);
  const key = new Uint8Array(randomBytes(64)), rec = new Uint8Array(randomBytes(64));
  const w = new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, key });
  const r = new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, key: rec, labelKey: key, track: F.TRACK_RECOVERY });
  const vault = await w.vault();
  const s = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, w.root(0, 0), r.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: 2_000_000_000n })]);
  const v = await info(vault);
  const data = Buffer.from(v.data[0], 'base64');
  if (!s.ok || data.length !== NEW) throw new Error(`prep: ${s.err} len ${data.length} expected ${NEW}`);
  fs.writeFileSync(`${OUT}/acc/vault.json`, JSON.stringify({ pubkey: vault, account: { lamports: Number(v.lamports), data: [data.subarray(0, OLD).toString('base64'), 'base64'],
    owner: v.owner, executable: false, rentEpoch: 0, space: OLD } }));
  fs.writeFileSync(`${OUT}/keys.json`, JSON.stringify({ key: Buffer.from(key).toString('hex') }));
  console.log('prepared', vault, 'old length', OLD);
} else {
  const payer = await funded(5);
  const { key } = JSON.parse(fs.readFileSync(`${OUT}/keys.json`));
  const w = new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, key: Uint8Array.from(Buffer.from(key, 'hex')) });
  const vault = await w.vault();
  check('an old-layout vault is loaded', Buffer.from((await info(vault)).data[0], 'base64').length === OLD);
  const fake = await generateKeyPairSigner();
  const before = await send(rpc, payer, [F.ixSessionTransfer(vault, fake, fake.address, 1n)]);
  check('the new program cannot read it before migration', errCode(before) === 3003, before.err?.slice(0, 60));
  // the owner's wallet against the old layout: its commits fail, and the wallet must say so rather than wait (13 Dec:
  // a devnet run sat four minutes in 'waiting' with every commit refused 3003)
  const early = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: payer.address, toAddress: payer.address, lamports: 1n } }, { timeoutMs: 8000 });
  check('before migration, the wallet reports the failed commit and its error', !early.done && early.log.includes('commit-failed') && /3003/.test(w.lastCommitErr || ''), `${early.log.join('>')}; ${String(w.lastCommitErr).slice(0, 50)}`);
  check('the client knows the current layout size', NEW === F.VAULT_SPACE, `${NEW} vs ${F.VAULT_SPACE}`);
  const stranger = await funded(1);
  const m = await send(rpc, stranger, [F.ixMigrate(vault, stranger)]);
  const after = Buffer.from((await info(vault)).data[0], 'base64');
  check('anyone can migrate it, and it grows to the new layout', m.ok && after.length === NEW, m.err?.slice(0, 60));
  const dv = F.decodeVault(after);
  check('the new session fields start empty', dv.session.scheme === 0 && dv.session.seq === 0n && dv.label.every((b, k) => b === w.lbl[k]));
  const m2 = await send(rpc, payer, [F.ixMigrate(vault, payer)]);
  check('migrating twice is a no-op', m2.ok && Buffer.from((await info(vault)).data[0], 'base64').length === NEW, m2.err?.slice(0, 60));
  const to = (await generateKeyPairSigner()).address;
  const run = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } });
  const bal = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value;
  check('the owner key still controls the migrated vault', run.done && bal === 1_000_000n);
  const notOurs = await send(rpc, payer, [F.ixMigrate(payer.address, payer)]);
  check('an account the program does not own is refused', !notOurs.ok, notOurs.err?.slice(0, 60));
  console.log(bad ? `${bad} failed` : 'all migration checks passed');
}
