// Cross-check of proofs/ec/Session.ec against the program: random sequences of session grants, revocations and Ed25519
// session transfers on a local validator, each compared with the model's step (same rules as Session.ec, in JS):
// accepted or refused, and the vault's session fields afterwards. Falcon transfers are left to e2e S13.
//   RPC=http://127.0.0.1:8999 SEED=1 EVENTS=40 node test/session-model.mjs
import { createSolanaRpc, generateKeyPairSigner, lamports } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999', rpc = createSolanaRpc(RPC);
const SEED = Number(process.env.SEED || 1), EVENTS = Number(process.env.EVENTS || 40);
let x = SEED >>> 0; const rnd = () => { x = (x + 0x6D2B79F5) >>> 0; let t = x; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const pick = (a) => a[Math.floor(rnd() * a.length)];
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const P = { cluster: sha256(new TextEncoder().encode('solana-localnet')), a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };

// the model, exactly Session.ec's acc and eff: ED = 0 (SCHEME_ED25519); an ended session is all zero, key included,
// and the zero key is what both transfers refuse
const ended = (s) => ({ ...s, scheme: 0, live: false, exp: 0n, cap: 0n, spent: 0n });
function step(s, e, t) {
  if (e.type === 'grant') return { ok: true, s: { ...s, scheme: 0, live: true, exp: e.exp, cap: e.cap, spent: 0n, granted: s.granted + e.cap } };
  if (e.type === 'revoke') return { ok: true, s: ended(s) };
  const ok = s.scheme === 0 && s.live && t <= s.exp && s.spent + e.l <= s.cap;
  return ok ? { ok, s: { ...s, spent: s.spent + e.l, out: s.out + e.l } } : { ok, s };
}

const payer = await generateKeyPairSigner();
await rpc.requestAirdrop(payer.address, lamports(50_000_000_000n)).send();
while ((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);
const key = new Uint8Array(randomBytes(64)), rk = new Uint8Array(randomBytes(64));
const w = new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, key });
const r = new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, key: rk, labelKey: key, track: F.TRACK_RECOVERY });
const vault = await w.vault();
const reg = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, w.root(0, 0), r.root(0, 0)), getTransferSolInstruction({ source: payer, destination: vault, amount: 20_000_000_000n })]);
if (!reg.ok) throw new Error('register ' + reg.err);
const vs = async () => F.decodeVault(Buffer.from((await rpc.getAccountInfo(vault, { commitment: 'confirmed', encoding: 'base64' }).send()).value.data[0], 'base64')).session;
const slotOf = async (sig) => { for (let k = 0; k < 40; k++) { const tx = await rpc.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 1, encoding: 'json' }).send(); if (tx) return BigInt(tx.slot); await sleep(250); } throw new Error('no tx ' + sig); };

let m = { scheme: 0, live: false, exp: 0n, cap: 0n, spent: 0n, out: 0n, granted: 0n };
let sess = null; const old = [];
const to = (await generateKeyPairSigner()).address;
// fund the recipient above the rent minimum, so a tiny transfer is not refused by the runtime's rent rule, which is
// not a session rule (seed 3 found it: a 1-lamport transfer to an empty account)
await send(rpc, payer, [getTransferSolInstruction({ source: payer, destination: to, amount: 10_000_000n })]);
const base = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value;
let mismatches = 0, accepted = 0, refused = 0;
for (let n = 0; n < EVENTS; n++) {
  const u = rnd(); let e, ok, t = null;
  if (u < 0.2) {
    const now = BigInt(await rpc.getSlot({ commitment: 'confirmed' }).send());
    sess = await generateKeyPairSigner();
    e = { type: 'grant', cap: BigInt(pick([0, 1, 1_000_000, 3_000_000, 5_000_000])), exp: now + pick([25n, 100_000n]) };
    const g = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'session_grant', key: F.addrBytes(sess.address), expiresSlot: e.exp, cap: e.cap } });
    if (!g.done) throw new Error('grant did not execute ' + g.log.join('>') + ' / ' + [w.lastCommitErr, w.lastRevealErr, w.lastError].filter(Boolean).join(' / '));
    ok = true;
  } else if (u < 0.3) {
    e = { type: 'revoke' };
    const g = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'session_revoke' } });
    if (!g.done) throw new Error('revoke did not execute ' + g.log.join('>') + ' / ' + [w.lastCommitErr, w.lastRevealErr, w.lastError].filter(Boolean).join(' / '));
    if (sess) old.push(sess);
    ok = true;
  } else {
    // the current key, or now and then a key from an ended grant (the model gives the adversary every key)
    const signer = sess && !(old.length && rnd() < 0.15) ? sess : old.length ? pick(old) : await generateKeyPairSigner();
    const rem = m.cap - m.spent;
    e = { type: 'xfer', l: pick([0n, 1n, rem > 0n ? rem : 1n, rem + 1n, 700_000n]) };
    if (signer !== sess && m.live) { e.l = e.l; }
    const s = await send(rpc, payer, [F.ixSessionTransfer(vault, signer, to, e.l)]);
    t = await slotOf(s.sig);
    ok = s.ok;
    if (!ok && process.env.DEBUG) console.log('refused', n, s.err);
    // a transfer signed by a key other than the current one is refused by the program; the model, which gives the
    // adversary every key, would allow it under the current grant, so such events only count when the model refuses too
    if (signer !== sess && m.live) { const want = step(m, e, t); if (want.ok) { if (ok) { mismatches++; console.log(`MISMATCH ${n}: a stale key moved funds`); } continue; } }
  }
  const want = step(m, e, t);
  m = want.s; ok ? accepted++ : refused++;
  const v = await vs();
  const live = v.key.some((b) => b !== 0);
  const same = want.ok === ok && v.scheme === m.scheme && live === m.live && v.cap === m.cap && v.spent === m.spent && (!m.live || v.expiresSlot === m.exp);
  if (!same) { mismatches++; console.log(`MISMATCH ${n}: ${JSON.stringify(e, (_, y) => typeof y === 'bigint' ? String(y) : y)} slot ${t} program ${ok} model ${want.ok}; program spent ${v.spent} cap ${v.cap} scheme ${v.scheme} live ${live}; model spent ${m.spent} cap ${m.cap} scheme ${m.scheme} live ${m.live}`); }
}
const moved = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value - base;
console.log(`seed ${SEED}: ${EVENTS} events, ${accepted} accepted, ${refused} refused; moved ${moved}, model out ${m.out}, granted ${m.granted}`);
console.log(mismatches === 0 && moved === m.out && m.out <= m.granted ? 'PASS program and model agree' : `FAIL ${mismatches} mismatches`);
process.exit(mismatches === 0 && moved === m.out ? 0 : 1);
