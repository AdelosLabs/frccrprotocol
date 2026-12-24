// End-to-end tests of the guard (docs/GUARD.md) against a local validator running the FR-CCR program.
//   RPC=http://127.0.0.1:8999 node test/guard.mjs        ONLY=G1,G9 runs just those blocks
//   RPC=https://edgenet.solana.com node test/guard.mjs    on edgenet; accounts keep the local tag, whose short
//   recovery wait the heir tests need (CLUSTER=solana-edgenet gives real waits: G1 to G5 pass, G6 is refused)
//   RPC=<devnet> PAYER=~/.config/solana/id.json FUND=0.5 node test/guard.mjs   devnet has no airdrops: pay from a key
import fs from 'node:fs';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, lamports, AccountRole } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send, errCode, E } from '../wallet.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const cluster = sha256(new TextEncoder().encode(process.env.CLUSTER || 'solana-localnet'));
const P = { cluster, a_log2: 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };
const results = [];
const want = (k) => !process.env.ONLY || process.env.ONLY.split(',').includes(k);
const check = (name, ok, detail = '') => { results.push(ok); console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? '  (' + detail + ')' : ''}`); };
const rid = () => new Uint8Array(randomBytes(16));
const Z48 = new Uint8Array(48);

// PAYER=<keypair file>: on a cluster without airdrops (devnet), the payer and every key the tests fund are paid from it
const HUB = process.env.PAYER ? await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.PAYER, 'utf8')))) : null;
const FUND = Number(process.env.FUND || 2); // SOL each test account starts with
async function funded(sol = 5) {
  if (HUB && sol >= 100) return HUB;
  const s = await generateKeyPairSigner();
  if (HUB) {
    const r = await send(rpc, HUB, [getTransferSolInstruction({ source: HUB, destination: s.address, amount: BigInt(Math.round(Math.min(sol, 0.05) * 1e9)) })]);
    if (!r.ok) throw new Error('funding failed: ' + r.err);
    return s;
  }
  await rpc.requestAirdrop(s.address, lamports(BigInt(sol * 1e9))).send();
  for (let k = 0; k < 60; k++) { const { value } = await rpc.getBalance(s.address, { commitment: 'confirmed' }).send(); if (value > 0n) return s; await sleep(300); }
  throw new Error('airdrop failed');
}
const balance = async (a) => (await rpc.getBalance(a, { commitment: 'confirmed' }).send()).value;
const fresh = async () => (await generateKeyPairSigner()).address;
const transferKind = (to, lam) => ({ type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: lam });
const slotNow = async () => Number(await rpc.getSlot({ commitment: 'processed' }).send());
async function untilSlot(target) { while ((await slotNow()) <= Number(target)) await sleep(400); }

async function newAccount(payer, fundSol = FUND) {
  const mainKey = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
  const mk = (o) => new Wallet({ params: P, rpc: RPC, finalRpcs: [RPC, RPC], payer, ...o });
  const main = mk({ key: mainKey });
  const rec = mk({ key: recKey, labelKey: mainKey, track: F.TRACK_RECOVERY });
  const vault = await main.vault();
  const r = await send(rpc, payer, [F.ixRegister(vault, payer, main.lbl, P, main.root(0, 0), rec.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: BigInt(fundSol * 1e9) })]);
  if (!r.ok) throw new Error('register failed: ' + r.err);
  return { mainKey, recKey, main, rec, vault, mk };
}
const state = async (vault) => {
  const { value } = await rpc.getAccountInfo(vault, { commitment: 'confirmed', encoding: 'base64' }).send();
  return F.decodeVault(Buffer.from(value.data[0], 'base64'));
};
/** Run one request on wallet `w` and return the action bytes it executed or held (for execute_held). */
async function runTau(w, kind) {
  const req = { requestId: rid(), kind };
  const L = await w.latest();
  const T = F.project(L.v, L.slot, w.track);
  const tau = w.action(T, Number(T.cur.i), req);
  const r = await w.run(req);
  return { r, tau, req };
}
/** Step a request until its reveal fails; return the program's error code (or null after 90 s). */
async function revealError(w, kind) {
  const req = { requestId: rid(), kind }; w.revealErrs = [];
  const t0 = Date.now();
  while (Date.now() - t0 < 90_000) { await w.step(req); if (w.revealErrs.length) return errCode({ err: w.revealErrs[0] }); await sleep(300); }
  return null;
}

async function main() {
  const payer = await funded(100);
  console.log('payer funded; program', F.PROGRAM);

  // G1: the policy holds what is outside it, and the held action executes only after the hold
  if (want('G1')) {
    const a = await newAccount(payer);
    const pol = await a.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n } });
    let g = (await state(a.vault)).guard;
    check('G1a from no policy, setting one executes at once', pol.done && g.active && g.cap === 100_000_000n && g.hold === 400n);
    const x = await fresh();
    const r1 = await a.main.run({ requestId: rid(), kind: transferKind(x, 50_000_000n) });
    check('G1b a transfer inside the cap executes', r1.done && (await balance(x)) === 50_000_000n);
    const y = await fresh();
    const h = await runTau(a.main, transferKind(y, 60_000_000n));
    g = (await state(a.vault)).guard;
    check('G1c a transfer over the cap is held, not paid', h.r.done && (await balance(y)) === 0n && g.held !== null && F.eq(g.held.digest, F.heldDigest(h.tau)));
    const early = await send(rpc, payer, [F.ixExecuteHeld(a.vault, h.tau, a.main.remaining(h.req.kind))]);
    check('G1e the held action cannot execute before its hold is over', errCode(early) === E.NotMature && (await balance(y)) === 0n,
      `${early.err?.slice(0, 80)}; slot ${await slotNow()}, mature ${g.held.mature}`);
    const busy = await revealError(a.main, transferKind(await fresh(), 70_000_000n));
    check('G1d a second outside-policy action is refused while one is held', busy === E.HoldBusy, String(busy));
    await untilSlot(g.held.mature);
    const wrong = await send(rpc, payer, [F.ixExecuteHeld(a.vault, F.cat(h.tau.subarray(0, h.tau.length - 1), Uint8Array.of(9)), a.main.remaining(h.req.kind))]);
    check('G1f other bytes are not the held action', errCode(wrong) === E.NotHeld || errCode(wrong) === E.BadAction, String(errCode(wrong)));
    const ok = await send(rpc, payer, [F.ixExecuteHeld(a.vault, h.tau, a.main.remaining(h.req.kind))]);
    g = (await state(a.vault)).guard;
    check('G1g after the hold anyone executes it', ok.ok && (await balance(y)) === 60_000_000n && g.held === null && g.winSpent === 110_000_000n, ok.err?.slice(0, 120));
    const loosen = await runTau(a.main, { type: 'set_policy', cap: 500_000_000n, window: 5000n, hold: 400n });
    g = (await state(a.vault)).guard;
    check('G1h loosening the policy is held too', loosen.r.done && g.held !== null && g.cap === 100_000_000n);
  }

  // G2: the everyday key's veto cancels a held action
  if (want('G2')) {
    const a = await newAccount(payer);
    await a.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 10_000_000n, window: 5000n, hold: 60n } });
    const y = await fresh();
    const h = await runTau(a.main, transferKind(y, 20_000_000n));
    const s0 = await state(a.vault);
    // the old bare veto: the main key's current credential revealed with no commitment. Refused now: a withheld copy
    // of it could be committed under a different action and revealed after the window closed.
    { const T = F.project(s0, await slotNow(), F.TRACK_MAIN); const i = Number(T.cur.i), j = T.cur.j, c = a.main.ctx(T.epoch, i, j), sc = F.secret(a.main.key, c);
      const bare = await send(rpc, payer, [F.ixVeto(a.vault, F.TRACK_MAIN, i, j, sc, F.head(c, sc), a.main.tree(T.epoch, i).path(j))]);
      check('G2d a bare veto by the main key is refused, and reveals nothing usable', errCode(bare) === E.WrongTrack && (await state(a.vault)).guard.held !== null, String(errCode(bare))); }
    const v = await a.main.veto();
    const s = await state(a.vault);
    check('G2a the main key vetoes the held action with a committed Veto action', v.ok && s.guard.held === null && s.main.i === s0.main.i + 1n && !s.guard.locked, v.err?.slice(0, 120));
    await untilSlot((await slotNow()) + 61);
    const x = await send(rpc, payer, [F.ixExecuteHeld(a.vault, h.tau, a.main.remaining(h.req.kind))]);
    check('G2b a vetoed action never executes', errCode(x) === E.NotHeld && (await balance(y)) === 0n);
    const z = await fresh();
    const r = await a.main.run({ requestId: rid(), kind: transferKind(z, 5_000_000n) });
    check('G2c the owner carries on after a veto', r.done && (await balance(z)) === 5_000_000n);
  }

  // G3: the recovery key's veto locks the account until the recovery track rotates
  if (want('G3')) {
    const a = await newAccount(payer);
    await a.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 50_000_000n, window: 5000n, hold: 30n } });
    const v = await a.rec.veto();
    let s = await state(a.vault);
    check('G3a the recovery key vetoes and locks', v.ok && s.guard.locked && s.rec.j === 1, v.err?.slice(0, 120));
    const y = await fresh();
    const h = await runTau(a.main, transferKind(y, 1_000_000n));
    s = await state(a.vault);
    check('G3b while locked even a small transfer is held', h.r.done && s.guard.held !== null && (await balance(y)) === 0n);
    await untilSlot(s.guard.held.mature);
    const x = await send(rpc, payer, [F.ixExecuteHeld(a.vault, h.tau, a.main.remaining(h.req.kind))]);
    check('G3c and a held action cannot mature while locked', errCode(x) === E.Locked && (await balance(y)) === 0n);
  }

  // G3d: the lost-phone flow a reviewer traced. The owner starts a claim, then a recovery-key veto is attempted while
  // it is pending. The wallet refuses to send it. A veto sent anyway (an old wallet) is refused by the program, but its
  // secret is public; finishing the claim skips that attempt, so recovery mode never stands on it.
  if (want('G3')) {
    const a = await newAccount(payer);
    const L = await state(a.vault);
    const T = F.project(L, await slotNow(), F.TRACK_RECOVERY), i = Number(T.cur.i), j = T.cur.j;
    const c = a.rec.ctx(T.epoch, i, j), sc = F.secret(a.rec.key, c);
    const cl = await send(rpc, payer, [F.ixRecoveryClaim(a.vault, i, j, sc, F.head(c, sc), a.rec.tree(T.epoch, i).path(j))]);
    let fin = await a.rec.finalized();
    for (let k = 0; k < 60 && !(fin && fin.v.claimAt !== 0n); k++) { await sleep(500); fin = await a.rec.finalized(); }
    const w = await a.rec.veto();
    check('G3d with a claim pending, the wallet refuses to send a recovery veto', cl.ok && !w.ok && /claim is pending/.test(String(w.err)), String(w.err).slice(0, 90));
    const c1 = a.rec.ctx(T.epoch, i, j + 1), s1 = F.secret(a.rec.key, c1);
    const forced = await send(rpc, payer, [F.ixVeto(a.vault, F.TRACK_RECOVERY, i, j + 1, s1, F.head(c1, s1), a.rec.tree(T.epoch, i).path(j + 1))]);
    check('G3e a recovery veto sent anyway is refused (and has now published attempt j+1)', errCode(forced) === E.ClaimPending, String(forced.err).slice(0, 80));
    let done = { ok: false };
    for (let k = 0; k < 90 && !done.ok; k++) { await sleep(1000); done = await send(rpc, payer, [F.ixRecoveryFinish(a.vault)]); }
    const s = await state(a.vault);
    check('G3f finishing the claim skips the exposed attempt: recovery mode starts at j+2', done.ok && s.mode === 1 && s.rec.j === j + 2, `${done.ok} mode ${s.mode} rec.j ${s.rec.j} (j ${j})`);
  }

  // G4 + G5: guardians veto for a deposit; the duress code vetoes and locks
  if (want('G4')) {
    const a = await newAccount(payer);
    const gseed = new Uint8Array(randomBytes(48)), dseed = new Uint8Array(randomBytes(48));
    await a.main.run({ requestId: rid(), kind: { type: 'batch', items: [
      { type: 'set_guardians', tips: [F.chainTip(gseed), Z48], deposit: 5_000_000n },
      { type: 'set_duress', tip: F.chainTip(dseed) },
      { type: 'set_policy', cap: 10_000_000n, window: 5000n, hold: 200n }] } });
    let s = await state(a.vault);
    check('G4a guardians, duress and policy set in one batch', s.guard.guardians[0] && s.guard.duress && s.guard.active);
    await runTau(a.main, transferKind(await fresh(), 20_000_000n));
    const gp = await funded(1);
    const b0 = await balance(a.vault);
    const x0 = F.chainCredential(gseed, 0);
    const v = await send(rpc, gp, [F.ixVetoChain(a.vault, gp, 0, x0)]);
    s = await state(a.vault);
    check('G4b a guardian vetoes, and pays the account the veto deposit', v.ok && s.guard.held === null && (await balance(a.vault)) - b0 === 5_000_000n, v.err?.slice(0, 120));
    const again = await send(rpc, gp, [F.ixVetoChain(a.vault, gp, 0, x0)]);
    check('G4c the same chain value never vetoes twice', errCode(again) === E.BadChain);
    const v2 = await send(rpc, gp, [F.ixVetoChain(a.vault, gp, 0, F.chainCredential(gseed, 1))]);
    check('G4d the next value down the chain does', v2.ok && (await state(a.vault)).guard.guardians[0].uses === 2);
    const d = await send(rpc, payer, [F.ixVetoChain(a.vault, payer, 2, F.chainCredential(dseed, 0))]);
    check('G5 the duress code vetoes and locks', d.ok && (await state(a.vault)).guard.locked, d.err?.slice(0, 120));
  }

  // G6: inheritance: the heir's claim waits, the owner cancels it by acting, and an unanswered claim pays the heir
  if (want('G6')) {
    const a = await newAccount(payer);
    const hseed = new Uint8Array(randomBytes(48)), heir = await fresh();
    const short = await revealError(a.main, { type: 'set_heir', to: F.addrBytes(heir), tip: F.chainTip(hseed), wait: 10n });
    check('G6a an heir must wait at least as long as a recovery claim', short === E.BadAction, String(short));
    const set = await a.main.run({ requestId: rid(), kind: { type: 'set_heir', to: F.addrBytes(heir), tip: F.chainTip(hseed), wait: 40n } });
    const c1 = await send(rpc, payer, [F.ixHeirClaim(a.vault, F.chainCredential(hseed, 0))]);
    let s = await state(a.vault);
    check('G6b the heir starts the wait', set.done && c1.ok && s.guard.heir.claimAt > 0n, c1.err?.slice(0, 120));
    await a.main.run({ requestId: rid(), kind: { type: 'noop' } });
    s = await state(a.vault);
    check('G6c any action by the owner cancels the claim', s.guard.heir.claimAt === 0n);
    const c2 = await send(rpc, payer, [F.ixHeirClaim(a.vault, F.chainCredential(hseed, 1))]);
    const early = await send(rpc, payer, [F.ixHeirFinish(a.vault, heir)]);
    check('G6d the heir cannot finish before the wait', c2.ok && errCode(early) === E.HeirNotDue);
    s = await state(a.vault);
    await untilSlot(s.guard.heir.claimAt + s.guard.heir.wait);
    const before = await balance(a.vault);
    const fin = await send(rpc, payer, [F.ixHeirFinish(a.vault, heir)]);
    s = await state(a.vault);
    const got = await balance(heir);
    check('G6e after the wait the heir receives the balance above rent and the account freezes', fin.ok && got > 0n && got < before && s.mode === 2, fin.err?.slice(0, 120));
  }

  // G7: a device gets its own key branch, acts on its own, and is cut off alone
  if (want('G7')) {
    const a = await newAccount(payer);
    const dk = new Uint8Array(randomBytes(64));
    const dev = a.mk({ key: dk, labelKey: a.mainKey, track: F.GUARD.TRACK_DEVICE0 });
    const add = await a.main.run({ requestId: rid(), kind: { type: 'add_device', d: 0, root: dev.root(0, 0) } });
    const x = await fresh();
    const r = await dev.run({ requestId: rid(), kind: transferKind(x, 3_000_000n) });
    let s = await state(a.vault);
    check('G7a a device acts with its own branch', add.done && r.done && (await balance(x)) === 3_000_000n && s.guard.devices[0].i === 1n);
    const m = await a.main.run({ requestId: rid(), kind: transferKind(x, 1_000_000n) });
    check('G7b the main key is unaffected', m.done && (await balance(x)) === 4_000_000n);
    await a.main.run({ requestId: rid(), kind: { type: 'revoke_device', d: 0 } });
    s = await state(a.vault);
    const blocked = await dev.run({ requestId: rid(), kind: transferKind(x, 1_000_000n) }, { timeoutMs: 8000 });
    check('G7c a revoked device can no longer act', !s.guard.devices[0].active && !blocked.done && (await balance(x)) === 4_000_000n);
  }

  // G8: outcome-bound actions: the committed balance ranges are checked after the run
  if (want('G8')) {
    const a = await newAccount(payer);
    const x = await fresh(), vb = F.addrBytes(a.vault);
    const bound = (min) => ({ type: 'bound', expect: [{ account: vb, address: a.vault, what: 0, min, max: 0n }], inner: transferKind(x, 10_000_000n) });
    const ok = await a.main.run({ requestId: rid(), kind: bound(-10_000_000n) });
    check('G8a an action inside its committed range executes', ok.done && (await balance(x)) === 10_000_000n);
    const bad = await revealError(a.main, bound(-9_999_999n));
    check('G8b an action whose effect leaves the range reverts whole', bad === E.OutcomeOutOfBounds && (await balance(x)) === 10_000_000n, String(bad));
  }

  // G9: hash-only quick pay: a Winternitz session, one transaction per payment, no lattice
  if (want('G9')) {
    const a = await newAccount(payer);
    const L = await a.main.latest();
    const i0 = Number(L.v.main.i), epoch = L.v.epoch;
    const seed = F.wotsSeed(a.mainKey, a.main.lbl, epoch, 0, i0);
    const t0 = Date.now(); const tree = F.wotsTree(seed, a.main.lbl, epoch); const ms = Date.now() - t0;
    const g = await a.main.run({ requestId: rid(), kind: { type: 'session_grant_wots', root: F.wotsRoot(tree), expiresSlot: BigInt(L.slot) + 1_000_000n, cap: 30_000_000n } });
    let s = await state(a.vault);
    check('G9a a Winternitz session is granted and records its cell', g.done && s.session.scheme === 2 && s.guard.wotsCell === BigInt(i0), `tree built in ${ms} ms`);
    const pay = async (to, lam, seq, leaf = Number(seq - s.guard.wotsBase), mutate) => {
      const m = F.wotsMsg(F.addrBytes(F.PROGRAM), a.main.lbl, epoch, seq, F.addrBytes(to), lam);
      const sig = F.wotsSign(seed, a.main.lbl, epoch, leaf, m);
      if (mutate) sig[7] ^= 1;
      return send(rpc, payer, [F.ixSessionTransferWots(a.vault, to, lam, seq, sig, F.wotsPath(tree, leaf))], { version: 1, cu: 1_400_000 });
    };
    const x = await fresh();
    const p1 = await pay(x, 2_000_000n, s.session.seq);
    let cu = null;
    if (p1.ok) {
      for (let k = 0; k < 20 && cu === null; k++) {
        const t = await rpc.getTransaction(p1.sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 1, encoding: 'json' }).send().catch(() => null);
        if (t?.meta) cu = Number(t.meta.computeUnitsConsumed); else await sleep(500);
      }
    }
    check('G9b a hash-only quick payment lands in one transaction', p1.ok && (await balance(x)) === 2_000_000n, `${cu} CU` + (p1.err ? ' ' + p1.err.slice(0, 120) : ''));
    const replay = await pay(x, 2_000_000n, s.session.seq);
    check('G9c the same counter never pays twice', errCode(replay) === E.SessionReplay);
    s = await state(a.vault);
    const forged = await pay(x, 2_000_000n, s.session.seq, undefined, true);
    check('G9d a changed signature is refused', errCode(forged) === E.BadSessionSignature);
    const p2 = await pay(x, 3_000_000n, s.session.seq);
    check('G9e the next leaf pays the next payment', p2.ok && (await balance(x)) === 5_000_000n);
    s = await state(a.vault);
    const over = await pay(x, 26_000_000n, s.session.seq);
    check('G9f the session cap holds', errCode(over) === E.SessionCap);
  }

  // G11 and G12: the precise call rule (GUARD.md section 8). A bound call runs inside the policy when the guard can follow
  // every account it is passed, and is checked after it ran; anything else is held as before.
  const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', WSOL = 'So11111111111111111111111111111111111111112';
  const MEMO = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr';
  const u64 = (n) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; };
  const cat = (...p) => { const o = new Uint8Array(p.reduce((n, x) => n + x.length, 0)); let k = 0; for (const x of p) { o.set(x, k); k += x.length; } return o; };
  const signerMeta = (s) => ({ address: s.address, role: AccountRole.WRITABLE_SIGNER, signer: s });
  const createAccount = (payer, acct, lam, space, owner) => ({ programAddress: '11111111111111111111111111111111',
    accounts: [signerMeta(payer), signerMeta(acct)], data: cat(new Uint8Array([0, 0, 0, 0]), u64(lam), u64(space), F.addrBytes(owner)) });
  const tokenIx = (accounts, data) => ({ programAddress: TOKEN, accounts, data });
  const W = (a) => ({ address: a, role: AccountRole.WRITABLE });
  const R = (a) => ({ address: a, role: AccountRole.READONLY });
  // ask the cluster: devnet lowered its rent, and a wrapped SOL account funded above rent starts with that excess as its
  // balance, which a hard-coded mainnet figure would hand every token account here
  const RENT_TA = await rpc.getMinimumBalanceForRentExemption(165n).send(), RENT_MINT = await rpc.getMinimumBalanceForRentExemption(82n).send();
  /** A token account of `mint` held by `owner`, with `extra` lamports on top of rent (wrapped SOL: its amount). */
  async function tokenAccount(payer, mint, owner, extra = 0n) {
    const t = await generateKeyPairSigner();
    const r = await send(rpc, payer, [createAccount(payer, t, RENT_TA + extra, 165, TOKEN),
      tokenIx([W(t.address), R(mint)], cat(new Uint8Array([18]), F.addrBytes(owner)))]);
    if (!r.ok) throw new Error('token account: ' + r.err);
    return t.address;
  }
  async function newMint(payer) {
    const m = await generateKeyPairSigner();
    const r = await send(rpc, payer, [createAccount(payer, m, RENT_MINT, 82, TOKEN),
      tokenIx([W(m.address)], cat(new Uint8Array([20, 0]), F.addrBytes(payer.address), new Uint8Array([0])))]);
    if (!r.ok) throw new Error('mint: ' + r.err);
    return m.address;
  }
  const amountOf = async (a) => {
    const { value } = await rpc.getAccountInfo(a, { commitment: 'confirmed', encoding: 'base64' }).send();
    return value ? Buffer.from(value.data[0], 'base64').readBigUInt64LE(64) : null;
  };
  const meta = (addr, w, s = false) => ({ pubkey: F.addrBytes(addr), address: addr, isSigner: s, isWritable: w });
  const tokenCall = (metas, data) => ({ type: 'invoke', program: F.addrBytes(TOKEN), programAddress: TOKEN, metas, data });
  const onToken = (acct, min, max = 0n) => ({ account: F.addrBytes(acct), address: acct, what: 1, min, max });

  if (want('G11')) {
    const zero = (v) => [{ account: F.addrBytes(v), address: v, what: 0, min: 0n, max: 0n }];
    const memo = (v, metas) => ({ type: 'bound', expect: zero(v), inner: { type: 'invoke', program: F.addrBytes(MEMO), programAddress: MEMO,
      metas: [meta(v, false, true), ...metas], data: new TextEncoder().encode('frccr') } });
    // a program that is not on the allow list could do anything the vault's signature lets it, with accounts the
    // guard never sees (a deposit at an address derived from the vault): held, even passed nothing but the vault
    const a = await newAccount(payer);
    await a.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n } });
    const off = await runTau(a.main, memo(a.vault, []));
    let g = (await state(a.vault)).guard;
    check('G11a a bound call to a program off the allow list is held, whatever its accounts', off.r.done && g.held !== null && F.eq(g.held.digest, F.heldDigest(off.tau)),
      off.r.log?.join('>'));
    // the same call once the program is on the list runs inside the policy
    const b = await newAccount(payer);
    await b.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n, allow: [F.addrBytes(MEMO)] } });
    const ran = await runTau(b.main, memo(b.vault, []));
    g = (await state(b.vault)).guard;
    check('G11b with the program on the allow list, the same call runs inside the policy', ran.r.done && g.held === null, ran.r.log?.join('>'));
    // a listed program given a writable account of an unlisted program: the guard cannot follow it, so it is held
    const votes = await rpc.getVoteAccounts({ commitment: 'confirmed' }).send();
    const vote = votes.current[0]?.votePubkey;
    const h = await runTau(b.main, memo(b.vault, [meta(vote, true)]));
    g = (await state(b.vault)).guard;
    check('G11c a listed call given a writable account of an unlisted program is held, not run', h.r.done && g.held !== null && F.eq(g.held.digest, F.heldDigest(h.tau)),
      h.r.log?.join('>'));
  }

  if (want('G12')) {
    const a = await newAccount(payer);
    await a.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n } });
    const ws = await tokenAccount(payer, WSOL, a.vault, 20_000_000n);   // the vault's wrapped SOL
    const sink = await tokenAccount(payer, WSOL, await fresh());         // someone else's
    const send5 = (n) => ({ type: 'bound', expect: [onToken(ws, -5_000_000n)],
      inner: tokenCall([meta(ws, true), meta(sink, true), meta(a.vault, false, true)], cat(new Uint8Array([3]), u64(n))) });
    const s0 = (await state(a.vault)).guard;
    const r1 = await runTau(a.main, send5(5_000_000n));
    let s = (await state(a.vault)).guard;
    check('G12a a wrapped SOL payment inside its bound runs at once, charged to the window', r1.r.done && s.held === null
      && (await amountOf(sink)) === 5_000_000n && s.winSpent - s0.winSpent === 5_000_000n, `spent ${s.winSpent - s0.winSpent}`);
    const over = await revealError(a.main, send5(6_000_000n));
    check('G12b more wrapped SOL than the bound lets go reverts', over === E.OutcomeOutOfBounds && (await amountOf(sink)) === 5_000_000n, String(over));
    // a token the vault holds: a call may add to it, never take from it or hand it to someone else
    const mint = await newMint(payer);
    const tok = await tokenAccount(payer, mint, a.vault), theirs = await tokenAccount(payer, mint, await fresh());
    const m = await send(rpc, payer, [tokenIx([W(mint), W(tok), { address: payer.address, role: AccountRole.READONLY_SIGNER, signer: payer }], cat(new Uint8Array([7]), u64(1000)))]);
    const tokBound = (data, metas) => ({ type: 'bound', expect: [onToken(ws, 0n)], inner: tokenCall(metas, data) });
    const take = await revealError(a.main, tokBound(cat(new Uint8Array([3]), u64(100)), [meta(tok, true), meta(theirs, true), meta(a.vault, false, true)]));
    check('G12c a call that takes a token the vault holds reverts', m.ok && take === E.CallBrokeRule && (await amountOf(tok)) === 1000n, String(take));
    const approve = await revealError(a.main, tokBound(cat(new Uint8Array([4]), u64(100)), [meta(tok, true), meta(await fresh(), false), meta(a.vault, false, true)]));
    check('G12d a call that names a delegate on the vault\'s tokens reverts', approve === E.CallBrokeRule, String(approve));
    // while locked every call is held, cleared or not
    const v = await a.rec.veto();
    const h = await runTau(a.main, send5(1_000_000n));
    s = (await state(a.vault)).guard;
    check('G12e while locked, a call that would clear is held', v.ok && s.locked && h.r.done && s.held !== null && (await amountOf(sink)) === 5_000_000n,
      h.r.log?.join('>'));
  }

  // G10: pipelining by default: a queue of three runs each next commitment inside the previous reveal
  if (want('G13')) {
    // The allow list (GUARD.md section 4): every new entry waits out the hold, the first included, since an entry is
    // also a program calls may reach; and while a list is set, session grants and tips above TIP_FREE wait too,
    // since a session key and a tip pay addresses the list never sees.
    const a = await newAccount(payer);
    await a.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n } });
    const first = await runTau(a.main, { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n, allow: [F.addrBytes(MEMO)] });
    let g = (await state(a.vault)).guard;
    check('G13a listing a first program on an empty allow list is held', first.r.done && g.held !== null && F.eq(g.held.digest, F.heldDigest(first.tau)) && g.allow.length === 0,
      first.r.log?.join('>'));
    const b = await newAccount(payer);
    const to = await fresh();
    await b.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n, allow: [F.addrBytes(to)] } });
    const grant = await runTau(b.main, { type: 'session_grant', key: F.addrBytes(await fresh()), expiresSlot: 2n ** 40n, cap: 10_000_000n });
    g = (await state(b.vault)).guard;
    check('G13b with a list, a session grant is held', grant.r.done && g.held !== null && F.eq(g.held.digest, F.heldDigest(grant.tau)), grant.r.log?.join('>'));
    const c = await newAccount(payer);
    await c.main.run({ requestId: rid(), kind: { type: 'set_policy', cap: 100_000_000n, window: 5000n, hold: 400n, allow: [F.addrBytes(to)] } });
    const small = await runTau(c.main, { type: 'batch', items: [transferKind(to, 1_000_000n), { type: 'tip', lamports: 5_000n }] });
    g = (await state(c.vault)).guard;
    const ranSmall = small.r.done && g.held === null && (await balance(to)) === 1_000_000n;
    const big = await runTau(c.main, { type: 'tip', lamports: 10_000_000n });
    g = (await state(c.vault)).guard;
    check('G13c with a list, a small tip runs and a large one is held', ranSmall && big.r.done && g.held !== null && F.eq(g.held.digest, F.heldDigest(big.tau)),
      `${small.r.log?.join('>')} | ${big.r.log?.join('>')}`);
  }

  if (want('G10')) {
    const a = await newAccount(payer);
    const xs = [await fresh(), await fresh(), await fresh()];
    const t0 = Date.now();
    const out = await a.main.runQueue(xs.map((x, k) => ({ requestId: rid(), kind: transferKind(x, BigInt(1_000_000 * (k + 1))) })));
    const ms = Date.now() - t0;
    const bal = await Promise.all(xs.map(balance));
    const rode = out.slice(1).every((r) => !r.log.includes('committed'));
    check('G10 a queue of three executes in order, each later commitment riding in the reveal before it',
      out.every((r) => r.done) && bal.every((b, k) => b === BigInt(1_000_000 * (k + 1))) && rode, `${ms} ms; logs ${out.map((r) => r.log.join('>')).join(' | ')}`);
  }

  const pass = results.filter(Boolean).length;
  console.log(`\n${pass}/${results.length} passed`);
  process.exit(pass === results.length ? 0 : 1);
}
main().catch((e) => { console.error(e); process.exit(1); });
