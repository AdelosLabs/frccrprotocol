// End-to-end tests against a local validator running the FR-CCR program. Each scenario checks one claim.
//   RPC=http://127.0.0.1:8999 node test/e2e.mjs
import { createSolanaRpc, generateKeyPairSigner, lamports, address } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import http from 'node:http';
import * as F from '../frccr.mjs';
import { Wallet, send, errCode, E } from '../wallet.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
// WALLET=wasm runs every scenario with decisions made by the Rust core compiled to WebAssembly
const Impl = process.env.WALLET === 'wasm' ? (await loadCore(), WasmWallet) : Wallet;

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const cluster = sha256(new TextEncoder().encode('solana-localnet'));
// BANDED=1 runs every scenario on banded trees (docs/SKEWED-TREE.md): same attempt counts, different paths
const SHAPE = process.env.BANDED === '1' ? F.SHAPE_BANDED : 0;
const P = { cluster, a_log2: SHAPE | 2, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };
const results = [];
// ONLY=S5,S8 runs just those scenario blocks (the local ledger grows fast on this machine)
const want = (k) => !process.env.ONLY || process.env.ONLY.split(',').includes(k);
const check = (name, ok, detail = '') => { results.push(ok); console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? '  (' + detail + ')' : ''}`); };

async function funded(sol = 5) {
  const s = await generateKeyPairSigner();
  await rpc.requestAirdrop(s.address, lamports(BigInt(sol * 1e9))).send();
  for (let k = 0; k < 60; k++) { const { value } = await rpc.getBalance(s.address, { commitment: 'confirmed' }).send(); if (value > 0n) return s; await sleep(300); }
  throw new Error('airdrop failed');
}
const balance = async (a) => (await rpc.getBalance(a, { commitment: 'confirmed' }).send()).value;
const rid = () => new Uint8Array(randomBytes(16));
const transferKind = (to, lam) => ({ type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: lam });

async function newAccount(params, payer, fundSol = 2) {
  const mainKey = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
  const mk = (o) => new Impl({ params, rpc: RPC, finalRpcs: [RPC, RPC], payer, ...o });
  const main = mk({ key: mainKey });
  const rec = mk({ key: recKey, labelKey: mainKey, track: F.TRACK_RECOVERY });
  const vault = await main.vault();
  const r = await send(rpc, payer, [F.ixRegister(vault, payer, main.lbl, params, main.root(0, 0), rec.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: BigInt(fundSol * 1e9) })]);
  if (!r.ok) throw new Error('register failed: ' + r.err + ' (payer has ' + (await balance(payer.address)) + ' lamports)');
  return { mainKey, recKey, main, rec, vault, mk };
}
const state = async (vault, commitment = 'confirmed') => {
  const { value } = await rpc.getAccountInfo(vault, { commitment, encoding: 'base64' }).send();
  return F.decodeVault(Buffer.from(value.data[0], 'base64'));
};
async function untilSlot(target) { while ((await rpc.getSlot({ commitment: 'processed' }).send()) <= BigInt(target)) await sleep(400); }
async function untilDead(vault) { const v = await state(vault); await untilSlot(v.openAt + BigInt(P.dcom + P.drev) + 1n); }

async function main() {
  const payer = await funded(100); // every scenario registers accounts with 2 SOL each; 20 ran out by S13
  console.log('payer funded; program', F.PROGRAM, '; wallet:', Impl.name);

  // S1: one owner, one action
  if (want('S1')) {
    const a = await newAccount(P, payer);
    const to = (await generateKeyPairSigner()).address;
    const r = await a.main.run({ requestId: rid(), kind: transferKind(to, 50_000_000n) });
    const v = await state(a.vault, 'finalized');
    check('S1 an owner with only a key moves funds', r.done && (await balance(to)) === 50_000_000n && v.main.i === 1n, r.log.join('>') + (a.main.revealErrs ? ' ' + a.main.revealErrs.slice(0, 2).join(' | ').slice(0, 300) : ''));
  }

  // S2 + S3: two stateless devices of one owner; different requests both execute once, the same request executes once
  if (want('S2')) {
    const a = await newAccount(P, payer);
    const p2 = await funded(5);
    const d1 = a.main, d2 = a.mk({ key: a.mainKey, payer: p2 });
    const to1 = (await generateKeyPairSigner()).address, to2 = (await generateKeyPairSigner()).address;
    const [r1, r2] = await Promise.all([d1.run({ requestId: rid(), kind: transferKind(to1, 10_000_000n) }),
                                       d2.run({ requestId: rid(), kind: transferKind(to2, 20_000_000n) })]);
    check('S2 two devices, two requests: both execute', r1.done && r2.done && (await balance(to1)) === 10_000_000n && (await balance(to2)) === 20_000_000n);
    const to3 = (await generateKeyPairSigner()).address; const same = rid();
    const [r3, r4] = await Promise.all([d1.run({ requestId: same, kind: transferKind(to3, 7_000_000n) }),
                                       d2.run({ requestId: same, kind: transferKind(to3, 7_000_000n) })]);
    check('S3 two devices, same request: executes exactly once', r3.done && r4.done && (await balance(to3)) === 7_000_000n);
  }

  // S4: junk fills the window; the attempt dies; the owner gets through on the next attempt; junk pays the owner
  if (want('S4')) {
    const a = await newAccount(P, payer);
    const atk = await funded(5);
    const before = await balance(a.vault);
    for (let k = 0; k < P.m; k++) await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, 0, 0, new Uint8Array(randomBytes(64)))]);
    let revealedAt = null;
    a.main.onReveal = (_ix, at) => { revealedAt = at; return true; };
    const to = (await generateKeyPairSigner()).address;
    const r = await a.main.run({ requestId: rid(), kind: transferKind(to, 5_000_000n) });
    const gained = (await balance(a.vault)) - before + 5_000_000n;
    check('S4 a full window of junk costs one attempt, not the account', r.done && revealedAt?.j === 1 && (await balance(to)) === 5_000_000n,
      `revealed at attempt ${revealedAt?.j}`);
    check('S4 the junk deposits went to the account', gained >= BigInt(P.m) * BigInt(P.d0), `vault gained ${gained} incl. owner deposit`);
  }

  // S5: a censored reveal leaks the credential; it is useless to the attacker, and the owner continues
  if (want('S5')) {
    const a = await newAccount(P, payer);
    const atk = await funded(5);
    let leak = null;
    a.main.onReveal = (ix, at) => { leak = { ix, ...at }; return false; };
    const to = (await generateKeyPairSigner()).address; const req = { requestId: rid(), kind: transferKind(to, 3_000_000n) };
    while (!leak) { await a.main.step(req); await sleep(800); }
    const evil = (await generateKeyPairSigner()).address;
    const v = await state(a.vault);
    const cx = (j) => ({ ...a.main.ctx(v.epoch, leak.i, j) });
    const tauEvil = F.encodeAction({ cluster, program: F.addrBytes(F.PROGRAM), label: a.main.lbl, epoch: v.epoch, track: 0, i: leak.i,
      requestId: rid(), nextRoot: new Uint8Array(48), kind: transferKind(evil, 1_000_000_000n) });
    const cEvil = F.commitment(cx(leak.j), tauEvil, leak.s);
    const r1 = await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, leak.i, leak.j, cEvil)]);
    check('S5 with the leaked secret, a new commitment in the same attempt is refused', errCode(r1) === E.WindowClosed, r1.err?.slice(0, 60));
    const hd = F.head(cx(leak.j), leak.s);
    const r2 = await send(rpc, atk, [F.ixReveal(a.vault, 0, leak.i, leak.j, leak.s, hd, a.main.tree(v.epoch, leak.i).path(leak.j), tauEvil,
      [{ address: evil, role: 1 }])]);
    check('S5 and it opens nothing it did not commit', errCode(r2) === E.NotCommitted, r2.err?.slice(0, 60));
    await untilDead(a.vault);
    const r3 = await send(rpc, atk, [leak.ix]);
    check('S5 after the attempt dies, replaying the owner\'s reveal is refused', errCode(r3) === E.NotCurrent || errCode(r3) === E.NotRevealPhase, r3.err?.slice(0, 60));
    // the attacker tries the old secret on the next attempt
    const cEvil2 = F.commitment(cx(leak.j + 1), tauEvil, leak.s);
    await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, leak.i, leak.j + 1, cEvil2)]);
    const v2 = await state(a.vault); await untilSlot(v2.openAt + BigInt(P.dcom) + BigInt(Math.min(32, P.drev / 2)) + 1n); // past the guard's fallback
    const hd2 = F.head(cx(leak.j + 1), leak.s);
    const r4 = await send(rpc, atk, [F.ixReveal(a.vault, 0, leak.i, leak.j + 1, leak.s, hd2, a.main.tree(v.epoch, leak.i).path(leak.j + 1), tauEvil,
      [{ address: evil, role: 1 }])]);
    check('S5 the old secret does not work on the next attempt', errCode(r4) === E.BadCredential, r4.err?.slice(0, 60));
    a.main.onReveal = null;
    const r5 = await a.main.run(req);
    check('S5 the owner\'s request still executes, the attacker gets nothing', r5.done && (await balance(to)) === 3_000_000n && (await balance(evil)) === 0n);
  }

  // S6: binding completeness: a relayer swapping the destination is refused
  if (want('S6')) {
    const a = await newAccount(P, payer);
    const atk = (await generateKeyPairSigner()).address, to = (await generateKeyPairSigner()).address;
    let tampered = null;
    a.main.onReveal = (ix) => {
      if (tampered) return true;
      const bad = { ...ix, accounts: [ix.accounts[0], { address: atk, role: 1 }] };
      tampered = send(rpc, payer, [bad]); return false;
    };
    const r = await a.main.run({ requestId: rid(), kind: transferKind(to, 4_000_000n) });
    const t = await tampered;
    check('S6 a reveal with a swapped destination account is refused', errCode(t) === E.AccountsMismatch, t.err?.slice(0, 60));
    check('S6 and the committed destination is paid', r.done && (await balance(to)) === 4_000_000n && (await balance(atk)) === 0n);
  }

  // S7: arbitrary CPI with the account's PDA as signer (SPL Memo)
  if (want('S7')) {
    const a = await newAccount(P, payer);
    const memo = address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
    const kind = { type: 'invoke', program: F.addrBytes(memo), programAddress: memo,
      metas: [{ pubkey: F.addrBytes(a.vault), address: a.vault, isSigner: true, isWritable: false }],
      data: new TextEncoder().encode('signed by a hash-only account') };
    const r = await a.main.run({ requestId: rid(), kind });
    check('S7 the account signs a CPI (SPL Memo) through its PDA', r.done, a.main.lastRevealErr?.slice(0, 80) || '');
  }

  // S10: the finality guard: right after the close, a reveal must prove the close is final
  if (want('S10')) {
    const a = await newAccount(P, payer);
    const to = (await generateKeyPairSigner()).address;
    const req = { requestId: rid(), kind: transferKind(to, 1_000_000n) };
    while ((await a.main.step(req)) !== 'committed') await sleep(500);
    const v = await state(a.vault);
    const d = v.openAt + BigInt(P.dcom);
    await untilSlot(d + 1n);
    const T = F.project(v, Number(d) + 1);
    const cx = a.main.ctx(v.epoch, 0, 0), s = F.secret(a.mainKey, cx), hd = F.head(cx, s);
    const tau = a.main.action(T, 0, req);
    const mk = (votes) => F.ixReveal(a.vault, 0, 0, 0, s, hd, a.main.tree(v.epoch, 0).path(0), tau, a.main.remaining(req.kind), votes);
    const r1 = await send(rpc, payer, [mk([])]);
    check('S10 a reveal right after the close, with no finality witness, is refused', errCode(r1) === E.FinalityNotProven, r1.err?.slice(0, 60));
    const r2 = await send(rpc, payer, [mk([F.SYSTEM])]);
    check('S10 a witness that is not a vote account is refused', errCode(r2) === E.NotAVoteAccount, r2.err?.slice(0, 60));
    const r3 = await send(rpc, payer, [mk(await a.main.voteWitnesses())]);
    check('S10 real vote accounts whose root is still before the close are refused', errCode(r3) === E.FinalityNotProven, r3.err?.slice(0, 60));
    const r = await a.main.run(req);
    check('S10 once the close is final, the owner\'s reveal (with witnesses) executes', r.done && (await balance(to)) === 1_000_000n);
  }

  // S11: one commit and one reveal pay for a batch of actions, including a relayer tip
  if (want('S11')) {
    const a = await newAccount(P, payer);
    const to1 = (await generateKeyPairSigner()).address, to2 = (await generateKeyPairSigner()).address;
    const relayer = await funded(1);
    a.main.payer = relayer;
    const before = await balance(relayer.address);
    const kind = { type: 'batch', items: [transferKind(to1, 1_000_000n), transferKind(to2, 2_000_000n), { type: 'tip', lamports: 3_000_000n, toAddress: relayer.address }] };
    const r = await a.main.run({ requestId: rid(), kind });
    const sigs = await rpc.getSignaturesForAddress(a.vault, { commitment: 'confirmed' }).send();
    const after = await balance(relayer.address);
    check('S11 a batch of three actions executes under one commit and one reveal', r.done && (await balance(to1)) === 1_000_000n && (await balance(to2)) === 2_000_000n && sigs.length === 3,
      `${sigs.length} transactions touched the account`);
    check('S11 the relayer tip covers the relayer\'s fees and deposit', after > before, `relayer net ${after - before} lamports`);
  }

  // S12: a session key under the hash-only key: fast single-transaction transfers within a cap, revocable, expiring
  if (want('S12')) {
    const a = await newAccount(P, payer);
    const sess = await generateKeyPairSigner();
    const to = (await generateKeyPairSigner()).address;
    let now = await rpc.getSlot({ commitment: 'processed' }).send();
    const g = await a.main.run({ requestId: rid(), kind: { type: 'session_grant', key: F.addrBytes(sess.address), expiresSlot: now + 2000n, cap: 3_000_000n } });
    const s1 = await send(rpc, payer, [F.ixSessionTransfer(a.vault, sess, to, 1_000_000n)]);
    const s2 = await send(rpc, payer, [F.ixSessionTransfer(a.vault, sess, to, 2_000_000n)]);
    check('S12 the session key moves funds in one transaction each, within its cap', g.done && s1.ok && s2.ok && (await balance(to)) === 3_000_000n);
    const s3 = await send(rpc, payer, [F.ixSessionTransfer(a.vault, sess, to, 1n)]);
    check('S12 beyond its cap the session key is refused', errCode(s3) === E.SessionCap, s3.err?.slice(0, 60));
    const rv = await a.main.run({ requestId: rid(), kind: { type: 'session_revoke' } });
    const s4 = await send(rpc, payer, [F.ixSessionTransfer(a.vault, sess, to, 1n)]);
    check('S12 after the hash-only key revokes it, the session key is refused', rv.done && errCode(s4) === E.NoSession, s4.err?.slice(0, 60));
    now = await rpc.getSlot({ commitment: 'processed' }).send();
    const sess2 = await generateKeyPairSigner();
    await a.main.run({ requestId: rid(), kind: { type: 'session_grant', key: F.addrBytes(sess2.address), expiresSlot: now + 5n, cap: 3_000_000n } });
    const s5 = await send(rpc, payer, [F.ixSessionTransfer(a.vault, sess2, to, 1n)]);
    check('S12 an expired session key is refused', errCode(s5) === E.SessionExpired, s5.err?.slice(0, 60));
  }

  // S13: a Falcon-512 session key under the hash-only key: one-transaction spending with no Shor-recoverable key
  if (want('S13')) {
    const core = await loadCore();
    const a = await newAccount(P, payer);
    const { sk, pk } = core.falconKey(a.mainKey, a.main.lbl, 0, 0);
    const again = core.falconKey(a.mainKey, a.main.lbl, 0, 0);
    const kp = core.falconPrepare(pk);
    const to = (await generateKeyPairSigner()).address, toB = F.addrBytes(to), prog = F.addrBytes(F.PROGRAM);
    const pay = async (seq, lamports, signedLamports = lamports, signedSeq = seq) => {
      const m = core.falconMsg(prog, a.main.lbl, 0, signedSeq, toB, signedLamports);
      const sig = core.falconSign(sk, new Uint8Array(randomBytes(32)), m);
      return { r: await send(rpc, payer, [F.ixSessionTransferFalcon(a.vault, to, lamports, seq, kp, sig)], { version: 1, cu: 1_400_000 }), sig };
    };
    let now = await rpc.getSlot({ commitment: 'processed' }).send();
    const g = await a.main.run({ requestId: rid(), kind: { type: 'session_grant_falcon', pkHash: core.falconKeyHash(pk), expiresSlot: now + 4000n, cap: 3_000_000n } });
    const t1 = await pay(0n, 1_000_000n);
    let cu = null, bytes = null;
    if (t1.r.ok) {
      const tx = await rpc.getTransaction(t1.r.sig, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 1 }).send();
      cu = tx?.meta?.computeUnitsConsumed; bytes = tx ? Buffer.from(tx.transaction[0], 'base64').length : null;
    }
    check('S13 a Falcon session key derived from the owner key is the same on every device', Buffer.from(again.pk).equals(Buffer.from(pk)));
    check('S13 the Falcon session key moves funds in one transaction', g.done && t1.r.ok && (await balance(to)) === 1_000_000n, `${cu} CU, ${bytes} bytes ${t1.r.err?.slice(0, 80) || ''}${g.done ? '' : ' grant: ' + g.log.join('>')}${a.main.revealErrs ? ' reveal errors: ' + a.main.revealErrs.slice(0, 2).join(' | ').slice(0, 200) : ''}`);
    const rp = await send(rpc, payer, [F.ixSessionTransferFalcon(a.vault, to, 1_000_000n, 0n, kp, t1.sig)], { version: 1, cu: 1_400_000 });
    check('S13 a used signature cannot be replayed', errCode(rp) === E.SessionReplay, rp.err?.slice(0, 60));
    const rs = await send(rpc, payer, [F.ixSessionTransferFalcon(a.vault, to, 1_000_000n, 1n, kp, t1.sig)], { version: 1, cu: 1_400_000 });
    check('S13 an old signature under the next counter does not verify', errCode(rs) === E.BadSessionSignature, rs.err?.slice(0, 60));
    const m1 = core.falconMsg(prog, a.main.lbl, 0, 1n, toB, 1n), s1 = core.falconSign(sk, new Uint8Array(randomBytes(32)), m1);
    const raw = await send(rpc, payer, [F.ixSessionTransferFalcon(a.vault, to, 1n, 1n, pk, s1)], { version: 1, cu: 1_400_000 });
    check('S13 the raw public key in place of the prepared key is refused', errCode(raw) === E.NoSession, raw.err?.slice(0, 60));
    const bent = Uint8Array.from(kp); bent[5] ^= 1;
    const rb = await send(rpc, payer, [F.ixSessionTransferFalcon(a.vault, to, 1n, 1n, bent, s1)], { version: 1, cu: 1_400_000 });
    check('S13 a prepared key one bit off the granted one is refused', errCode(rb) === E.NoSession, rb.err?.slice(0, 60));
    const tm = await pay(1n, 2_000_000n, 1n);
    check('S13 a relayer cannot change the amount', errCode(tm.r) === E.BadSessionSignature, tm.r.err?.slice(0, 60));
    const t2 = await pay(1n, 2_000_000n);
    check('S13 the next transfer, signed for its counter, goes through', t2.r.ok && (await balance(to)) === 3_000_000n, t2.r.err?.slice(0, 60));
    const t3 = await pay(2n, 1n);
    check('S13 beyond its cap the Falcon session key is refused', errCode(t3.r) === E.SessionCap, t3.r.err?.slice(0, 60));
    const fake = await generateKeyPairSigner();
    const ed = await send(rpc, payer, [F.ixSessionTransfer(a.vault, fake, to, 1n)]);
    check('S13 no ed25519 signer can use a Falcon session', errCode(ed) === E.NoSession, ed.err?.slice(0, 60));
    const rv = await a.main.run({ requestId: rid(), kind: { type: 'session_revoke' } });
    const t4 = await pay(2n, 1n);
    check('S13 after the hash-only key revokes it, the Falcon session key is refused', rv.done && errCode(t4.r) === E.NoSession, t4.r.err?.slice(0, 60));
    now = await rpc.getSlot({ commitment: 'processed' }).send();
    await a.main.run({ requestId: rid(), kind: { type: 'session_grant_falcon', pkHash: core.falconKeyHash(pk), expiresSlot: now + 4000n, cap: 3_000_000n } });
    const rr = await send(rpc, payer, [F.ixSessionTransferFalcon(a.vault, to, 1_000_000n, 0n, kp, t1.sig)], { version: 1, cu: 1_400_000 });
    const v = await state(a.vault);
    check('S13 regranting the same key does not revive old signatures (the counter never resets)', errCode(rr) === E.SessionReplay && v.session.seq === 2n && v.session.scheme === 1, `seq ${v.session.seq}`);
  }

  // S14: pipelining; the next request's commitment rides in the current reveal's transaction
  if (want('S14')) {
    const a = await newAccount(P, payer);
    const to1 = (await generateKeyPairSigner()).address, to2 = (await generateKeyPairSigner()).address;
    const r1 = { requestId: rid(), kind: transferKind(to1, 1_000_000n) }, r2 = { requestId: rid(), kind: transferKind(to2, 2_000_000n) };
    const x1 = await a.main.run(r1, { next: r2 });
    const x2 = await a.main.run(r2);
    const sigs = await rpc.getSignaturesForAddress(a.vault, { commitment: 'confirmed' }).send();
    check('S14 two pipelined requests both execute, in four transactions instead of five', x1.done && x2.done
      && (await balance(to1)) === 1_000_000n && (await balance(to2)) === 2_000_000n && sigs.length === 4 && !x2.log.includes('committed'),
      `${sigs.length} transactions touched the account; second request ${x2.log.join('>')}`);
  }

  // S15: what a hostile relayer can do with the rest of a reveal's transaction (docs/REVEAL-TRANSACTION.md)
  if (want('S15')) {
    const a = await newAccount(P, payer);
    const relayer = await funded(1);
    let leak = null;
    a.main.onReveal = (ix, at) => { leak = { ix, ...at }; return false; };
    const to = (await generateKeyPairSigner()).address; const req = { requestId: rid(), kind: transferKind(to, 2_000_000n) };
    while (!leak) { await a.main.step(req); await sleep(800); }
    const starved = await send(rpc, relayer, [leak.ix], { version: 1, cu: 2_000 });
    check('S15 a relayer can make a reveal fail by starving it of compute', !starved.ok && /ComputationalBudgetExceeded|ProgramFailedToComplete|exceeded/i.test(starved.err || '') && (await balance(to)) === 0n, starved.err?.slice(0, 80));
    const junk = new Uint8Array(randomBytes(48));
    const before = await send(rpc, relayer, [F.ixCommit(a.vault, relayer, 0, leak.i, leak.j, junk), leak.ix], { version: 1 });
    check('S15 a commit placed before the reveal is refused, and takes the reveal down with it', errCode(before) === E.WindowClosed && (await balance(to)) === 0n,
      before.err?.slice(0, 60));
    const v0 = await state(a.vault);
    const junk2 = new Uint8Array(randomBytes(48));
    const after = await send(rpc, relayer, [leak.ix, F.ixCommit(a.vault, relayer, 0, leak.i + 1, 0, junk2)], { version: 1 });
    const v1 = await state(a.vault);
    check('S15 a commit appended after the reveal opens the next window; the committed action executes exactly', after.ok && (await balance(to)) === 2_000_000n
      && v1.main.i === BigInt(leak.i + 1) && v1.openAt !== F.NONE && v1.c.some((x) => F.eq(x, junk2)), after.err?.slice(0, 60) || `vault ${v0.main.i}>${v1.main.i}`);
    a.main.onReveal = null;
    const req2 = { requestId: rid(), kind: transferKind(to, 1_000_000n) };
    const r2 = await a.main.run(req2);
    check('S15 the owner\'s next request still executes in the window the relayer opened', r2.done && (await balance(to)) === 3_000_000n);
  }

  // S16: a provider that answers reads honestly but drops every transaction; the wallet broadcasts through another
  if (want('S16')) {
    const a = await newAccount(P, payer);
    let dropped = 0;
    const proxy = http.createServer((req, res) => {
      let body = '';
      req.on('data', (c) => { body += c; });
      req.on('end', async () => {
        const msg = JSON.parse(body);
        if (msg.method === 'sendTransaction') { // accept, report success, never forward
          dropped++;
          res.end(JSON.stringify({ jsonrpc: '2.0', id: msg.id, result: '1111111111111111111111111111111111111111111111111111111111111111' }));
          return;
        }
        const up = await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' }, body });
        res.end(await up.text());
      });
    });
    await new Promise((r) => proxy.listen(0, '127.0.0.1', r));
    const PROXY = `http://127.0.0.1:${proxy.address().port}`;
    const w = a.mk({ key: a.mainKey, rpc: PROXY, sendRpcs: [RPC] });
    const to = (await generateKeyPairSigner()).address;
    const r = await w.run({ requestId: rid(), kind: transferKind(to, 1_000_000n) }, { timeoutMs: 120_000 });
    proxy.close();
    check('S16 a provider that drops transactions cannot stop a wallet that also broadcasts elsewhere', r.done && dropped >= 2 && (await balance(to)) === 1_000_000n,
      `${dropped} transactions dropped by the provider; ${r.log.join('>')}`);
  }

  // S17: burn watch. The wallet's reveal is held back until its attempt dies; the wallet must notice, raise its fee,
  // say so, and still execute in a later attempt, paying the raised fee.
  if (want('S17')) {
    const a = await newAccount(P, payer);
    const burns = [];
    const w = a.mk({ key: a.mainKey, onBurn: (b) => burns.push(b) });
    let feeAtReveal = null;
    w.onReveal = () => { if (!burns.length) return false; feeAtReveal = w.fee; return true; };
    const to = (await generateKeyPairSigner()).address;
    const r = await w.run({ requestId: rid(), kind: transferKind(to, 1_000_000n) }, { timeoutMs: 180_000 });
    const sigs = await rpc.getSignaturesForAddress(a.vault, { commitment: 'confirmed' }).send();
    const last = await rpc.getTransaction(sigs[0].signature, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 1 }).send();
    check('S17 a burned attempt is noticed and reported', burns.length >= 1 && burns[0].burns >= 1 && burns[0].j >= 1, JSON.stringify(burns[0]));
    check('S17 the request still executes, and the reveal after the burn pays a priority fee', r.done && (await balance(to)) === 1_000_000n
      && feeAtReveal >= 10_000 && Number(last.meta.fee) > 5000, `fee ${feeAtReveal} micro-lamports/CU, last transaction paid ${last.meta.fee} lamports`);
    check('S17 a finished request restores the starting fee', w.fee === 0, `fee ${w.fee}`);
  }

  // S18: the commitment that opens a window pays M deposits; later ones in the window pay one
  if (want('S18')) {
    const a = await newAccount(P, payer);
    const atk = await funded(2);
    const v0 = await balance(a.vault);
    await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, 0, 0, new Uint8Array(randomBytes(48)))]);
    const v1 = await balance(a.vault);
    await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, 0, 0, new Uint8Array(randomBytes(48)))]);
    const v2 = await balance(a.vault);
    check('S18 the opening commitment pays M deposits, the next one pays one', v1 - v0 === BigInt(P.m) * BigInt(P.d0) && v2 - v1 === BigInt(P.d0),
      `opener ${v1 - v0}, second ${v2 - v1} lamports`);
  }

  // S19: a Solo action executes only alone in its transaction (compute budget instructions aside)
  if (want('S19')) {
    const a = await newAccount(P, payer);
    const relayer = await funded(1);
    let leak = null;
    a.main.onReveal = (ix, at) => { leak = { ix, ...at }; return false; };
    const to = (await generateKeyPairSigner()).address;
    const req = { requestId: rid(), kind: { type: 'solo', inner: transferKind(to, 2_000_000n) } };
    while (!leak) { await a.main.step(req); await sleep(800); }
    const memo = { programAddress: address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr'), accounts: [], data: new TextEncoder().encode('beside') };
    const withMemo = await send(rpc, relayer, [leak.ix, memo], { version: 1 });
    check('S19 a Solo reveal with another program beside it is refused', errCode(withMemo) === E.NotAlone && (await balance(to)) === 0n, withMemo.err?.slice(0, 60));
    const withCommit = await send(rpc, relayer, [leak.ix, F.ixCommit(a.vault, relayer, 0, leak.i + 1, 0, new Uint8Array(randomBytes(48)))], { version: 1 });
    check('S19 a Solo reveal with a commitment beside it is refused', errCode(withCommit) === E.NotAlone && (await balance(to)) === 0n, withCommit.err?.slice(0, 60));
    const alone = await send(rpc, relayer, [leak.ix], { version: 1, fee: 5_000 });
    check('S19 alone (with a priority fee) it executes', alone.ok && (await balance(to)) === 2_000_000n, alone.err?.slice(0, 60));
    a.main.onReveal = null;
    const r2 = await a.main.run({ requestId: rid(), kind: { type: 'solo', inner: transferKind(to, 1_000_000n) } }, { next: { requestId: rid(), kind: { type: 'noop' } } });
    check('S19 the wallet runs a Solo request end to end, without pipelining beside it', r2.done && (await balance(to)) === 3_000_000n, r2.log.join('>'));
  }

  // S20: seal. A wallet that opens a window fills it in the same transaction, so a secret that leaks while the window is
  // still open (a lying provider) cannot be used for another commitment, and the owner's request still executes.
  if (want('S20')) {
    const PS = { ...P, m: 4, dcom: 30 }; // room to act while the window is still open
    const a = await newAccount(PS, payer);
    const w = a.mk({ key: a.mainKey, seal: true });
    const to = (await generateKeyPairSigner()).address;
    const req = { requestId: rid(), kind: transferKind(to, 1_000_000n) };
    const v0 = await balance(a.vault);
    while ((await w.step(req)) !== 'committed') await sleep(400);
    const st = await state(a.vault);
    const gained = (await balance(a.vault)) - v0;
    check('S20 the opening transaction fills the window with the owner\'s digests', st.c.length === PS.m && gained === BigInt(2 * PS.m - 1) * BigInt(PS.d0),
      `${st.c.length} of ${PS.m} places, account gained ${gained}`);
    // a provider lied: the secret is out while the window is open
    const i = Number(st.main.i), j = st.main.j;
    const cx = w.ctx(st.epoch, i, j);
    const leaked = F.secret(a.mainKey, cx);
    const atk = await funded(1), evil = (await generateKeyPairSigner()).address;
    const tauEvil = F.encodeAction({ cluster, program: F.addrBytes(F.PROGRAM), label: w.lbl, epoch: st.epoch, track: 0, i,
      requestId: rid(), nextRoot: new Uint8Array(48), kind: transferKind(evil, 1_000_000_000n) });
    const r1 = await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, i, j, F.commitment(cx, tauEvil, leaked))]);
    check('S20 a commitment made with the leaked secret finds no place', errCode(r1) === E.WindowFull, r1.err?.slice(0, 60));
    const r = await w.run(req);
    check('S20 the owner\'s request still executes, the attacker gets nothing', r.done && (await balance(to)) === 1_000_000n && (await balance(evil)) === 0n, r.log.join('>'));
  }

  // S8 + S9: exhaustion moves to recovery; recovery can only rotate; after rotation a new key works
  if (want('S8')) {
    const P1 = { ...P, a_log2: SHAPE | 2 }; // 4 attempts: entering recovery by exhaustion skips one (machine::enter_recovery)
    const a = await newAccount(P1, payer);
    const atk = await funded(5);
    for (let k = 0; k < 4; k++) {
      await send(rpc, atk, [F.ixCommit(a.vault, atk, 0, 0, k, new Uint8Array(randomBytes(64)))]);
      await untilDead(a.vault);
    }
    await send(rpc, atk, [F.ixPoke(a.vault)]);
    const v = await state(a.vault);
    check('S8 burning every attempt moves the account to recovery, not to the attacker', v.mode === 1, `mode ${v.mode}`);
    check('S8b entering recovery skips the recovery attempt a withheld bare reveal could have exposed', v.rec.j === 1, `rec.j ${v.rec.j}`);
    // recovery may not move funds
    const badTo = (await generateKeyPairSigner()).address;
    const badReq = { requestId: rid(), kind: transferKind(badTo, 1_000_000n) };
    const steps = [];
    for (let t0 = Date.now(); !a.rec.lastRevealErr && Date.now() - t0 < 180_000;) { steps.push(await a.rec.step(badReq)); await sleep(800); }
    // the safety claim is the second check and does not depend on timing: nothing reached the recipient
    check('S9 the recovery key cannot move funds', /6013/.test(a.rec.lastRevealErr || ''),
      `${(a.rec.lastRevealErr || 'no reveal error').slice(0, 60)}; commit error ${(a.rec.lastCommitErr || 'none').slice(0, 60)}; steps ${[...new Set(steps)].join('>')}`);
    check('S9 and the recipient received nothing', (await balance(badTo)) === 0n);
    const newMain = new Uint8Array(randomBytes(64)), newRec = new Uint8Array(randomBytes(64));
    const nm = a.mk({ params: P1, key: newMain, labelKey: a.mainKey });
    const nr = a.mk({ params: P1, key: newRec, labelKey: a.mainKey, track: F.TRACK_RECOVERY });
    const v1 = await state(a.vault);
    const r = await a.rec.run({ requestId: rid(), kind: { type: 'rotate', mainRoot: nm.root(v1.epoch + 1, 0), recRoot: nr.root(v1.epoch + 1, 0) } });
    const v2 = await state(a.vault, 'finalized');
    check('S8 recovery rotates to new keys', r.done && v2.mode === 0 && v2.epoch === 1);
    const to = (await generateKeyPairSigner()).address;
    const r2 = await nm.run({ requestId: rid(), kind: transferKind(to, 2_000_000n) });
    check('S8 the new main key works', r2.done && (await balance(to)) === 2_000_000n);
  }

  const bad = results.filter((x) => !x).length;
  console.log(`\n${results.length - bad} passed, ${bad} failed`);
  process.exit(bad ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(1); });
