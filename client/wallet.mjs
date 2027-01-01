// The FR-CCR stateless wallet (FR-CCR.md section 2.4). A device holds only its key. Every decision is recomputed
// from the chain: the latest view decides when to commit, and only a finalized view that every configured provider
// agrees on may release a credential (Rule D). Trees are cached for speed; safety never reads the cache.

import { appendTransactionMessageInstructions, createSolanaRpc, createTransactionMessage, getBase64EncodedWireTransaction,
  getSignatureFromTransaction, pipe, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners, setTransactionMessageConfig, setTransactionMessageComputeUnitPrice, AccountRole, address,
  createSolanaRpcSubscriptions, getAddressDecoder, getAddressEncoder, compileTransaction, getTransactionEncoder } from '@solana/kit';
import * as F from './frccr.mjs';

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
// an action names accounts as 32 bytes (they are inside the signed action); the transaction needs them as addresses
const ad = getAddressDecoder();
const addrOf = (given, bytes) => given ?? ad.decode(bytes);

/** Send instructions in one transaction paid by `payer`; resolve with { ok, err, sig } once confirmed or failed. */
/** `fee` is a priority fee in micro-lamports per compute unit (0 for none). */
export async function send(rpc, payer, ixs, opts = {}) {
  // never throws: a failure to build or to reach the RPC comes back as { ok: false, err }
  try { return await sendOnce(rpc, payer, ixs, opts); }
  catch (e) { return { ok: false, err: String(e?.message || e).slice(0, 300) }; }
}

// A confirmed blockhash stays usable for about 150 blocks (about a minute). Reusing one for BH_TTL_MS saves a round
// trip per send and changes nothing a signature covers: every transaction still signs its own message. Fail closed:
// any failed or unconfirmed send drops the cached one, so a retry never carries the same bytes as a transaction the
// cluster has already judged (identical bytes share a signature, and its old status would come back).
const BH_TTL_MS = 15_000;
const bhCache = new WeakMap(); // rpc -> { bh, at }
async function blockhash(rpc) {
  const hit = bhCache.get(rpc);
  if (hit && Date.now() - hit.at < BH_TTL_MS) return hit.bh;
  const at = Date.now();
  const { value: bh } = await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send();
  bhCache.set(rpc, { bh, at });
  return bh;
}

// Signatures sent in the last RECENT_MS. Ed25519 signs deterministically, so the same message under the same blockhash
// is the same transaction: the cluster runs it once and reports that one result for both sends. A send whose bytes
// match a recent one therefore takes another blockhash first, so two sends are always two transactions (paying the
// same person the same amount twice must pay twice). Found by the e2e replay check, which re-sends identical bytes.
const RECENT_MS = 90_000;
const recent = new Map(); // signature -> when it was sent

/** The most a legacy or v0 transaction may hold on the wire. */
export const LEGACY_MAX = 1232;
// wire size of the unsigned transaction: signatures are fixed-size slots, so signing does not change it, and a
// wallet-adapter or hardware signer is asked once, for the transaction that is sent
const wireSize = (m) => getTransactionEncoder().getSizeFromValue(compileTransaction(m));

async function sendOnce(rpc, payer, ixs, { version = 0, cu = 200_000, also = [], fee = 0, trace = null, subs = null } = {}) {
  const t0 = Date.now(); const mark = (k) => { if (trace) trace.push([k, Date.now() - t0]); };
  const build = (bh) => pipe(createTransactionMessage({ version }), (m) => setTransactionMessageFeePayerSigner(payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m), (m) => appendTransactionMessageInstructions(ixs, m),
    // v1 transactions budget zero compute and zero loaded data unless set explicitly
    (m) => (version >= 1 ? setTransactionMessageConfig({ computeUnitLimit: cu, loadedAccountsDataSizeLimit: 1_000_000,
      ...(fee > 0 ? { priorityFeeLamports: BigInt(Math.ceil((fee * cu) / 1e6)) } : {}) }, m)
      : fee > 0 ? setTransactionMessageComputeUnitPrice(BigInt(fee), m) : m));
  let bh = await blockhash(rpc);
  mark('blockhash');
  // 'auto': the ordinary v0 format whenever the transaction fits it, since every wallet, explorer and indexer reads
  // v0, and v1 (4,096 bytes) only when it does not
  if (version === 'auto') {
    version = 0;
    try { if (wireSize(build(bh)) > LEGACY_MAX) version = 1; }
    catch { version = 1; }
    mark(`v${version}`);
  }
  let tx, sig;
  for (let tries = 0; ; tries++) {
    tx = await signTransactionMessageWithSigners(build(bh));
    sig = getSignatureFromTransaction(tx);
    if (!recent.has(sig)) break;
    bhCache.delete(rpc);
    if (tries >= 10) return { ok: false, err: 'no new blockhash for a repeated message', sig };
    if (tries > 0) await sleep(400); // the cluster's latest blockhash moves every slot
    bh = await blockhash(rpc);
  }
  const now = Date.now();
  for (const [k, at] of recent) { if (now - at > RECENT_MS) recent.delete(k); else break; } // oldest first
  recent.set(sig, now);
  mark('signed');
  const wire = getBase64EncodedWireTransaction(tx);
  const opts = { encoding: 'base64', preflightCommitment: 'confirmed', skipPreflight: true };
  // Subscribe while the send is in flight: confirmation takes at least a slot after sending, so the subscription is
  // registered long before it can fire. It only makes confirmation sooner: polling carries on behind it (more
  // slowly), and a dropped, refused or silent socket falls back to polling alone.
  const ac = new AbortController();
  let heard = subs
    ? subs.signatureNotifications(sig, { commitment: 'confirmed' }).subscribe({ abortSignal: ac.signal })
      .then(async (it) => { for await (const n of it) return n.value; return null; }).catch(() => null)
    : null;
  try { return await confirm(rpc, sig, wire, opts, also, mark, () => heard, (h) => { heard = h; }); }
  finally { ac.abort(); }
}

async function confirm(rpc, sig, wire, opts, also, mark, getHeard, setHeard) {
  const t0 = Date.now();
  // the same signed bytes to every extra provider: one signature, so it cannot execute twice, and no single
  // provider (or the leaders it forwards to) can keep it out alone
  for (const r of also) r.sendTransaction(wire, opts).send().catch(() => {});
  try {
    await rpc.sendTransaction(wire, opts).send();
    mark('sent');
  } catch (e) {
    bhCache.delete(rpc);
    if (!also.length) return { ok: false, err: String(e?.message || e), sig };
  }
  for (let k = 0; Date.now() - t0 < 60_000; k++) {
    let st;
    try { ({ value: [st] } = await rpc.getSignatureStatuses([sig]).send()); } catch { await sleep(1000); continue; }
    if (st?.err) bhCache.delete(rpc);
    if (st?.err) return { ok: false, err: JSON.stringify(st.err, (_, v) => typeof v === 'bigint' ? Number(v) : v), sig };
    if (st && (st.confirmationStatus === 'confirmed' || st.confirmationStatus === 'finalized')) { mark(`confirmed after ${k + 1} polls`); return { ok: true, sig }; }
    const heard = getHeard();
    if (!heard) { await sleep(250); continue; }
    const v = await Promise.race([heard, sleep(1000).then(() => undefined)]);
    if (v === null) { setHeard(null); continue; } // the socket ended without news: poll from here on
    if (v) {
      if (v.err) { bhCache.delete(rpc); return { ok: false, err: JSON.stringify(v.err, (_, x) => typeof x === 'bigint' ? Number(x) : x), sig }; }
      mark(`confirmed by subscription after ${k + 1} polls`); return { ok: true, sig };
    }
  }
  bhCache.delete(rpc); // never confirmed: the next attempt takes a fresh blockhash
  return { ok: false, err: 'timeout', sig };
}

/** Program error code from a failed send (Anchor custom errors start at 6000). */
export const errCode = (r) => { const m = /"Custom":(\d+)/.exec(r.err || ''); return m ? Number(m[1]) : null; };
export const E = { BadParams: 6000, Frozen: 6001, WrongTrack: 6002, NotCurrent: 6003, WindowClosed: 6004, Duplicate: 6005,
  WindowFull: 6006, NotRevealPhase: 6007, BadPath: 6008, BadCredential: 6009, NotCommitted: 6010, BadAction: 6011,
  DuplicateRequest: 6012, RecoveryOnlyRotates: 6013, AccountsMismatch: 6014, Insufficient: 6015, NoReentry: 6016,
  NotAVoteAccount: 6017, FinalityNotProven: 6018, NoSession: 6019, SessionExpired: 6020, SessionCap: 6021,
  SessionReplay: 6022, BadSessionSignature: 6023, NotAlone: 6024, ClaimPending: 6025, NoClaim: 6026, ClaimNotDue: 6027,
  RecoveryExhausted: 6028, HoldBusy: 6029, NotHeld: 6030, NotMature: 6031, Locked: 6032, BadChain: 6033, NoHeir: 6034,
  HeirNotDue: 6035, OutcomeOutOfBounds: 6036, NoAttemptToSpare: 6037, CallBrokeRule: 6038 };

/** Afterglow's post-quantum finality checkpoint (crates/frccr-core/src/afterglow.rs, docs/QUANTUM-STRICT.md). */
export const AFTERGLOW = { program: 'Afterg1owgMvi2UpoXsuQUsFYPEXR7MXJQfv3T5B1xGQ', latest: '4CMuo1Av846ucgabiWVtL7Kyub6SGjhfXNz1RoZyfXMk' };
const AG_DISC = Uint8Array.from([0xee, 0x54, 0x39, 0x5b, 0xde, 0x0a, 0xe5, 0xa7]);
const AG_HEADER = new TextEncoder().encode('afterglow-attestation\x02');
/** The shortest reveal phase quantum-strict accepts: three checkpoints of 64 slots. */
export const STRICT_MIN_DREV = F.STRICT_MIN_DREV;
/** Cell trees a wallet keeps in memory. */
export const TREE_CACHE = 4;
/** The epoch-stakes program and its `current` table (crates/frccr-core/src/finality.rs). */
export const STAKES = { program: 'Stakes3chUwJJn6hX3Ts5oBP9nJCjd6HRRLyFa1mzYH', current: '9rWmn3hLqDRk1o336UPsqCi7hsBys2mAdRcDtMPWDQVa' };
/** The slot a `Latest` account proves post-quantum final on the cluster with this genesis, or null. */
export function parseLatest(data, owner, genesis) {
  if (owner !== AFTERGLOW.program || !(data instanceof Uint8Array) || data.length !== 175 || !genesis || genesis.length !== 32) return null;
  if (!F.eq(data.subarray(0, 8), AG_DISC) || !F.eq(data.subarray(81, 103), AG_HEADER) || !F.eq(data.subarray(103, 135), genesis)) return null;
  const dv = new DataView(data.buffer, data.byteOffset, data.length);
  const slot = dv.getBigUint64(8, true);
  if (slot === 0n || dv.getBigUint64(135, true) !== slot) return null;
  return slot;
}
const ae = getAddressEncoder();

export class Wallet {
  /**
   * @param {object} o
   * @param {Uint8Array} o.key         this device's key (main key, or the recovery key for a recovery device)
   * @param {Uint8Array} o.labelKey    the main key's label source (the account's name); defaults to key
   * @param {Uint8Array} [o.lbl]       the label itself, for an account whose keys were rotated
   * @param {number} o.track           TRACK_MAIN or TRACK_RECOVERY
   * @param {object} o.params
   * @param {string} o.rpc             provider for the latest view and for sending
   * @param {string[]} o.finalRpcs     providers that must all agree on the finalized view (Rule D)
   * @param {object} o.payer           a kit signer that pays fees and deposits (a relayer; holds no authority)
   * @param {function} [o.onReveal]    test hook: receives the reveal instruction; return false to withhold it
   * @param {function} [o.onBurn]      called when an attempt of the current cell ends while the request is pending
   *                                   ({ burns, i, j, fee }): someone else's commitments, censorship, or a failed reveal
   * @param {number} [o.fee]           starting priority fee, micro-lamports per compute unit (default 0)
   * @param {boolean} [o.seal]         when this wallet opens a window, fill it in the same transaction (see fillers)
   * @param {boolean} [o.pqWitnesses]  also pass Afterglow's checkpoint and the stakes table as finality witnesses
   *                                   (default on; off for a program older than the quantum-strict release)
   * @param {boolean} [o.quantumStrict] release a secret only once Afterglow's post-quantum checkpoint, read in the same
   *                                   snapshot as the finalized vault by every provider, is at or past the close
   */
  constructor(o) {
    if (!(o.key instanceof Uint8Array) || o.key.length !== 64) throw new Error('FR-CCR keys are 64 bytes (512 bits)');
    Object.assign(this, o);
    this.labelKey ??= o.key;
    this.track ??= F.TRACK_MAIN;
    this.lbl = o.lbl ?? F.label(this.labelKey); // after a rotation the label no longer comes from the current key
    this.rpcC = createSolanaRpc(o.rpc);
    this.subs = o.ws ? createSolanaRpcSubscriptions(o.ws) : null; // optional: confirmation by subscription
    this.finals = (o.finalRpcs?.length ? o.finalRpcs : [o.rpc]).map((u) => createSolanaRpc(u));
    // extra providers every commit and reveal is also broadcast through (docs/REVEAL-TRANSACTION.md, rule 1)
    this.sendAlso = (o.sendRpcs || []).filter((u) => u !== o.rpc).map((u) => createSolanaRpc(u));
    this.trees = new Map();
    if (F.strict(this.params)) this.quantumStrict = true; // the account requires it on chain: the wallet follows
    // pass Afterglow's checkpoint and the stakes table as witnesses (on by default since devnet runs the quantum-strict
    // release, 1 January 2027). An older program refuses them and every reveal waits out the fallback: turn it off
    // there (edgenet, until its program is upgraded). A strict account always passes them.
    this.pqWitnesses = (this.pqWitnesses ?? true) || F.strict(this.params);
    if (this.quantumStrict && Number(this.params.drev) < STRICT_MIN_DREV) throw new Error(`quantum-strict needs a reveal phase of at least ${STRICT_MIN_DREV} slots`);
  }
  async vault() { return (this._v ??= await F.vaultAddress(this.lbl)); }
  /** The finality witnesses for the program's guard (docs/QUANTUM-STRICT.md), refreshed each minute:
   * - Afterglow's checkpoint, when it exists and is Afterglow's;
   * - with the epoch-stakes table for the current epoch: the table itself and its largest vote accounts until they
   *   hold half the stake (the program needs a third of those at or past the close), at most 24;
   * - otherwise the vote accounts of the three largest validators, as before.
   * An account that does not exist is never passed: the program would refuse it. */
  async voteWitnesses() {
    if (this.noWitness) return [];
    if (this._votes && Date.now() - this._votes.t < 60_000) return this._votes.v;
    if (!this.pqWitnesses) {
      const { current } = await this.rpcC.getVoteAccounts().send();
      const v = [...current].sort((a, b) => (b.activatedStake > a.activatedStake ? 1 : -1)).slice(0, 3).map((x) => x.votePubkey);
      this._votes = { t: Date.now(), v };
      return v;
    }
    const [{ value: [cp, tb] }, { epoch }] = await Promise.all([
      this.rpcC.getMultipleAccounts([AFTERGLOW.latest, STAKES.current], { commitment: 'confirmed', encoding: 'base64' }).send(),
      this.rpcC.getEpochInfo({ commitment: 'confirmed' }).send()]);
    const v = [];
    if (cp && cp.owner === AFTERGLOW.program) v.push(AFTERGLOW.latest);
    const t = tb && tb.owner === STAKES.program ? Buffer.from(tb.data[0], 'base64') : null;
    if (t && t.length >= 24 && t.readBigUInt64LE(0) === BigInt(epoch) && t.readUInt16LE(16) > 0) {
      const n = t.readUInt16LE(16), total = t.readBigUInt64LE(8);
      v.push(STAKES.current);
      let sum = 0n;
      for (let k = 0; k < Math.min(n, 24) && sum * 2n < total; k++) {
        sum += t.readBigUInt64LE(24 + 8 * k);
        v.push(ad.decode(t.subarray(24 + 8 * n + 32 * k, 24 + 8 * n + 32 * k + 32)));
      }
    } else {
      const { current } = await this.rpcC.getVoteAccounts().send();
      v.push(...[...current].sort((a, b) => (b.activatedStake > a.activatedStake ? 1 : -1)).slice(0, 3).map((x) => x.votePubkey));
    }
    this._votes = { t: Date.now(), v };
    return v;
  }
  ctx(epoch, i, j) {
    const p = this.params;
    return { paramsHash: F.paramsHash(p), cluster: p.cluster, program: F.addrBytes(F.PROGRAM), label: this.lbl, epoch, track: this.track, i, j };
  }
  // Cell trees, most recently used last. A wallet works on the current cell and the next, so a few are enough; keeping
  // every cell it ever touched grew without bound (a 2^16-attempt tree is tens of MB: the dare's relay ran out of heap)
  tree(epoch, i) {
    const k = `${epoch}/${i}`;
    let t = this.trees.get(k);
    if (t) this.trees.delete(k);
    else t = F.cellTree(this.key, this.ctx(epoch, i, 0), this.params);
    this.trees.set(k, t);
    while (this.trees.size > TREE_CACHE) this.trees.delete(this.trees.keys().next().value);
    return t;
  }
  root(epoch, i) { return this.tree(epoch, i).root; }

  async latest() {
    const v = await this.vault();
    const [{ value: acc }, slot] = await Promise.all([
      this.rpcC.getAccountInfo(v, { commitment: 'confirmed', encoding: 'base64' }).send(),
      this.rpcC.getSlot({ commitment: 'processed' }).send()]);
    if (!acc) return null;
    return { v: F.decodeVault(Buffer.from(acc.data[0], 'base64')), slot };
  }
  /** Rule D's view: every provider must return identical finalized account bytes; f is the lowest context slot. Under
   * quantum-strict each provider reads the vault and Afterglow's checkpoint in one call (one bank), the checkpoint must
   * agree too, and pq is the slot it proves (null when it proves nothing). */
  async finalized() {
    const v = await this.vault();
    if (!this.quantumStrict) {
      const rs = await Promise.all(this.finals.map((r) => r.getAccountInfo(v, { commitment: 'finalized', encoding: 'base64' }).send()));
      if (rs.some((r) => !r.value)) return null;
      const d0 = rs[0].value.data[0];
      if (rs.some((r) => r.value.data[0] !== d0)) return null; // providers disagree: wait
      return { v: F.decodeVault(Buffer.from(d0, 'base64')), f: rs.reduce((m, r) => (r.context.slot < m ? r.context.slot : m), rs[0].context.slot), pq: null };
    }
    const [g, rs] = await Promise.all([this.genesis(),
      Promise.all(this.finals.map((r) => r.getMultipleAccounts([v, AFTERGLOW.latest], { commitment: 'finalized', encoding: 'base64' }).send()))]);
    if (rs.some((r) => !r.value[0])) return null;
    const d0 = rs[0].value[0].data[0];
    if (rs.some((r) => r.value[0].data[0] !== d0)) return null;
    const f = rs.reduce((m, r) => (r.context.slot < m ? r.context.slot : m), rs[0].context.slot);
    const c0 = rs[0].value[1];
    const sameCp = c0 && rs.every((r) => r.value[1] && r.value[1].data[0] === c0.data[0] && r.value[1].owner === c0.owner);
    const pq = sameCp ? parseLatest(new Uint8Array(Buffer.from(c0.data[0], 'base64')), c0.owner, g) : null;
    return { v: F.decodeVault(Buffer.from(d0, 'base64')), f, pq };
  }
  /** The genesis hash every finalized provider agrees on (fetched once), or null while they disagree. */
  async genesis() {
    if (this._genesis) return this._genesis;
    const gs = await Promise.all(this.finals.map((r) => r.getGenesisHash().send()));
    if (gs.some((x) => x !== gs[0])) return null;
    return (this._genesis = new Uint8Array(ae.encode(gs[0])));
  }

  /** Build τ for this request at cell i. */
  action(v, i, req) {
    return F.encodeAction({ cluster: this.params.cluster, program: F.addrBytes(F.PROGRAM), label: this.lbl, epoch: v.epoch,
      track: this.track, i, requestId: req.requestId, nextRoot: this.root(v.epoch, i + 1), kind: req.kind });
  }
  remaining(kind) {
    if (kind.type === 'batch') return kind.items.flatMap((k) => this.remaining(k));
    // the program checks the transaction through the instructions sysvar, passed last
    if (kind.type === 'solo') return [...this.remaining(kind.inner), { address: F.INSTRUCTIONS_SYSVAR, role: AccountRole.READONLY }];
    // a bound's watched accounts follow the action's own, and come before a solo's sysvar
    if (kind.type === 'bound') {
      const inner = kind.inner.type === 'solo' ? kind.inner.inner : kind.inner;
      return [...this.remaining(inner), ...kind.expect.map((e) => ({ address: addrOf(e.address, e.account), role: AccountRole.READONLY })),
        ...(kind.inner.type === 'solo' ? [{ address: F.INSTRUCTIONS_SYSVAR, role: AccountRole.READONLY }] : [])];
    }
    if (kind.type === 'tip') return [{ address: kind.toAddress ?? this.payer.address, role: AccountRole.WRITABLE }];
    if (kind.type === 'transfer') return [{ address: addrOf(kind.toAddress, kind.to), role: AccountRole.WRITABLE }];
    if (kind.type === 'invoke') return [{ address: addrOf(kind.programAddress, kind.program), role: AccountRole.READONLY },
      ...kind.metas.map((m) => ({ address: addrOf(m.address, m.pubkey), role: m.isWritable ? AccountRole.WRITABLE : AccountRole.READONLY }))];
    return [];
  }

  /** Burn watch. An attempt that ends while this request is pending was spent without executing it: by junk
   * commitments that filled the window, by leaders that kept ours out, or by a reveal that failed. Each one doubles the
   * priority fee (from 10,000 to at most 2,000,000 micro-lamports per compute unit), moves sending to the next provider,
   * and is reported through onBurn so the owner sees it. A finished request restores the starting fee. */
  watch(T) {
    if (T.track !== this.track) return;
    const key = `${T.epoch}:${T.cur.i}`, j = T.cur.j, w = this.seen;
    this.seen = { key, j };
    if (!w || w.key !== key || j <= w.j) return;
    this.burns = (this.burns ?? 0) + (j - w.j);
    this.fee = Math.min(Math.max((this.fee ?? 0) * 2, 10_000), 2_000_000);
    if (this.sendAlso?.length) { this.sendAlso.push(this.rpcC); this.rpcC = this.sendAlso.shift(); }
    this.onBurn?.({ burns: this.burns, i: Number(T.cur.i), j, fee: this.fee });
  }

  /** Seal. When this wallet's commitment opens the window, the same transaction fills the other M - 1 places with
   * random digests that nobody can open. A secret that leaks before the close (a provider that lies about finality, so
   * the wallet reveals too early) then finds no free place for another commitment in that attempt. Every deposit goes to
   * the owner's own account: the cost is holding (2M - 1) d(j) for one action, and the fees. */
  fillers(T, vault, track, i, j) {
    if (!this.seal || T.phase !== 'idle') return [];
    return Array.from({ length: Number(T.params.m) - 1 }, () => F.ixCommit(vault, this.payer, track, i, j, globalThis.crypto.getRandomValues(new Uint8Array(48))));
  }

  /** One decision from the current chain state. Returns 'done' | 'waiting' | 'committed' | 'commit-failed' | 'revealed' |
   * 'withheld' | 'no-checkpoint' (quantum-strict: a new attempt would be next, but no post-quantum checkpoint is being
   * made, so the wallet waits without committing).
   * `next`, if given, is the request to run after this one: its commitment for cell i+1 rides in the same transaction
   * as this reveal (the reveal makes cell i+1 current), so in steady state an action costs one transaction. */
  async step(req, next) {
    // Both views are read together: each decision below uses one view alone (release reads only the finalized one,
    // Rule D), so their order never mattered, and in parallel a step costs one round trip instead of two.
    const [L, Fz] = await Promise.all([this.latest(), this.finalized()]);
    if (!L) return 'waiting';
    const has = (v, id) => v.recent.some((r) => F.eq(r, id));
    if (Fz && has(Fz.v, req.requestId)) return 'done';
    if (has(L.v, req.requestId)) return 'waiting'; // Rule D2
    const T = F.project(L.v, L.slot, this.track);
    if (!T.usable) return 'waiting';
    // the open window belongs to another of the owner's tracks (another device): wait for it to close
    if (T.openTrack !== null && T.openTrack !== this.track) return 'waiting';
    this.watch(T);
    const i = Number(T.cur.i), j = T.cur.j;
    const s = F.secret(this.key, this.ctx(T.epoch, i, j));
    const tau = this.action(T, i, req);
    const c = F.commitment(this.ctx(T.epoch, i, j), tau, s);
    const vault = await this.vault();
    let out = 'waiting';
    const wantCommit = (T.phase === 'idle' || T.phase === 'open') && !T.c.some((x) => F.eq(x, c));
    // a strict account never reveals on the time fallback, so a new attempt is worth starting only while a checkpoint
    // is being made (one within the last reveal phase). Without this the attempt dies and the wallet commits again,
    // paying each time, for as long as no checkpoint exists.
    if (wantCommit && this.quantumStrict && !(Fz && Fz.pq !== null && BigInt(L.slot) - Fz.pq <= BigInt(this.params.drev))) return 'no-checkpoint';
    if (wantCommit) {
      const r = await send(this.rpcC, this.payer, [F.ixCommit(vault, this.payer, this.track, i, j, c), ...this.fillers(T, vault, this.track, i, j)],
        // commits stay legacy-sized v0, except that a post-quantum typed fee payer can only sign v2
        { version: this.txVersion === 2 ? 2 : 0, also: this.sendAlso, fee: this.fee, subs: this.subs });
      // a failed commit is reported, never folded into 'waiting': its error is often the whole diagnosis
      if (!r.ok) { this.lastCommitErr = r.err; (this.commitErrs ??= []).push(r.err); }
      out = r.ok ? 'committed' : 'commit-failed';
    }
    // Rule D: release s only when the agreed finalized view shows this attempt closed with our digest in it
    if (Fz) {
      const Fv = Fz.v, ft = F.trackOf(Fv, this.track);
      const sameAttempt = ft !== null && Fv.mode === T.mode && Fv.epoch === T.epoch && Number(ft.i) === i && ft.j === j;
      const close = Fv.openAt + BigInt(this.params.dcom);
      const closed = Fv.openAt !== F.NONE && BigInt(Fz.f) >= close;
      // quantum-strict: a post-quantum checkpoint in the same snapshot must also be at or past the close
      const pqOk = !this.quantumStrict || (Fv.openAt !== F.NONE && Fz.pq !== null && Fz.pq >= close);
      if (sameAttempt && closed && pqOk && Fv.c.some((x) => F.eq(x, c)) && T.phase === 'reveal') {
        const hd = F.head(this.ctx(T.epoch, i, j), s);
        const ix = F.ixReveal(vault, this.track, i, j, s, hd, this.tree(T.epoch, i).path(j), tau, this.remaining(req.kind), await this.voteWitnesses());
        if (this.onReveal && this.onReveal(ix, { i, j, s }) === false) return 'withheld';
        const ixs = [ix];
        if (next && this.track === F.TRACK_MAIN && req.kind.type !== 'rotate' && req.kind.type !== 'solo') {
          const n = i + 1, cn = this.ctx(T.epoch, n, 0);
          ixs.push(F.ixCommit(vault, this.payer, this.track, n, 0, F.commitment(cn, this.action(T, n, next), F.secret(this.key, cn))));
        }
        // the ordinary format when the reveal fits it (a banded attempt-0 reveal does), v1 when it does not (a flat
        // reveal with its finality proof); a reveal that cannot be sent lets its attempt die
        const r = await send(this.rpcC, this.payer, ixs, { version: this.txVersion ?? 'auto', also: this.sendAlso, fee: this.fee, subs: this.subs });
        if (!r.ok) { this.lastRevealErr = r.err; (this.revealErrs ??= []).push(r.err); }
        out = r.ok ? 'revealed' : out;
      }
    }
    return out;
  }

  /** Veto: cancel the held action and any heir claim. A main or device key runs `{ type: 'veto' }` as an ordinary
   * committed action (a bare reveal of its credential could be withheld and reused for a different action). The
   * recovery key reveals its current credential directly, which also locks the account until the recovery track rotates. */
  async veto(opts = {}) {
    if (this.track !== F.TRACK_RECOVERY) {
      const r = await this.run({ requestId: crypto.getRandomValues(new Uint8Array(16)), kind: { type: 'veto' } }, opts);
      return r.done ? { ok: true } : { ok: false, err: this.lastRevealErr || this.lastCommitErr || r.log.join('>') };
    }
    const b = await this.bareRecovery();
    if (!b.ok) return b;
    const { i, j, epoch } = b, c = this.ctx(epoch, i, j), s = F.secret(this.key, c);
    return send(this.rpcC, this.payer, [F.ixVeto(await this.vault(), this.track, i, j, s, F.head(c, s), this.tree(epoch, i).path(j))]);
  }

  /** Rule D for bare reveals. A bare recovery reveal publishes its secret when it is sent, whether or not it lands, so
   * the wallet sends one only when the finalized view, identical across every provider, shows the account in main
   * mode, no claim pending, and two recovery attempts after the current one (frccr_core::machine::bare_spare). The
   * exposed attempt is then never above the program's current one, and entering recovery mode skips past it. */
  async bareRecovery() {
    if (this.track !== F.TRACK_RECOVERY) return { ok: false, err: 'only the recovery key reveals bare' };
    const fin = await this.finalized();
    if (!fin) return { ok: false, err: 'providers disagree on the finalized account, or it is missing: wait' };
    const T = F.project(fin.v, fin.f, F.TRACK_RECOVERY);
    if (T.mode !== 0) return { ok: false, err: 'the account is not in main mode' };
    if (T.claimAt !== 0n) return { ok: false, err: 'a recovery claim is pending: a recovery-key veto would be refused, and sending it would expose the next attempt' };
    if (!T.cur || !F.bareSpare(T.cur.j, T.params)) return { ok: false, err: 'no recovery attempt to spare' };
    return { ok: true, i: Number(T.cur.i), j: T.cur.j, epoch: T.epoch };
  }

  /** Start a recovery claim with the recovery key (bare, under the same rule as a recovery veto). */
  async claim() {
    const b = await this.bareRecovery();
    if (!b.ok) return b;
    const { i, j, epoch } = b, c = this.ctx(epoch, i, j), s = F.secret(this.key, c);
    return send(this.rpcC, this.payer, [F.ixRecoveryClaim(await this.vault(), i, j, s, F.head(c, s), this.tree(epoch, i).path(j))]);
  }

  /** Repeat `step` until the request is final (or time runs out). */
  async run(req, { timeoutMs = 240_000, pollMs = 250, next } = {}) {
    const t0 = Date.now(); const log = [];
    this.timeline = [{ s: 'start', ms: 0 }]; // each state change and when it was first seen, for latency breakdowns
    this.seen = null; this.fee0 ??= this.fee ?? 0;
    while (Date.now() - t0 < timeoutMs) {
      // A step re-reads everything from the chain and a request executes at most once, so after a transient error
      // (a rate limit, a dropped connection) the safe thing is to try the step again, not to give up mid-request.
      let s;
      try { s = await this.step(req, next); }
      catch (e) { s = 'retrying'; this.lastError = String(e?.message || e).slice(0, 300); (this.errors ??= []).push(this.lastError); await sleep(Math.max(pollMs, 2000)); }
      if (log[log.length - 1] !== s) { log.push(s); this.timeline.push({ s, ms: Date.now() - t0 }); }
      if (s === 'done') { this.fee = this.fee0; return { done: true, log }; }
      await sleep(pollMs);
    }
    return { done: false, log };
  }

  /**
   * Run several requests in order, pipelined: each reveal carries the next request's commitment, so in steady state
   * an action is one transaction. The default way to run more than one request; `run` without `next` is for one.
   * A failed request does not stop the rest: the next one re-reads the chain.
   */
  async runQueue(reqs, opts = {}) {
    const out = [];
    for (let k = 0; k < reqs.length; k++) out.push(await this.run(reqs[k], { ...opts, next: reqs[k + 1] }));
    return out;
  }
}
export { address };
