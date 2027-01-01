// FR-CCR wallet with its decisions made by the Rust core compiled to WebAssembly (crates/frccr-wasm).
// This file only moves bytes: it fetches the two views, hands them to Rust, and sends what Rust decides.
// Works in Node and browsers (pass the module bytes or a URL to `loadCore`).

import * as F from './frccr.mjs';
import { Wallet, send, AFTERGLOW, parseLatest } from './wallet.mjs';

let core = null;

/** Load the WebAssembly core once. `src` is a Uint8Array/ArrayBuffer, a URL string, or omitted (Node: local file). */
export async function loadCore(src) {
  if (core) return core;
  let bytes = src;
  if (!bytes) { const fs = await import('node:fs'); bytes = fs.readFileSync(new URL('./frccr_wasm.wasm', import.meta.url)); }
  else if (typeof bytes === 'string') bytes = await (await fetch(bytes)).arrayBuffer();
  const { instance } = await WebAssembly.instantiate(bytes, {});
  const x = instance.exports;
  const mem = () => new Uint8Array(x.memory.buffer);
  const call = (fn, input, ...pre) => {
    const p = x.alloc(input.length); mem().set(input, p);
    const rc = fn(...pre, p, input.length);
    x.dealloc(p, input.length);
    if (rc !== 0) throw new Error(`frccr core error ${rc}`);
    return mem().slice(x.out_ptr(), x.out_ptr() + x.out_len());
  };
  core = {
    label: (key) => call(x.label, key),
    walletNew: (key, lbl, track, program, params) => new DataView(call(x.wallet_new, F.cat(key, lbl, Uint8Array.of(track), program, F.encodeParams(params))).buffer).getUint32(0, true),
    root: (h, epoch, i) => { const rc = x.wallet_root(h, epoch, BigInt(i)); if (rc) throw new Error('root'); return mem().slice(x.out_ptr(), x.out_ptr() + x.out_len()); },
    decide: (h, input) => call(x.wallet_decide, input, h),
    /** `decide` with the slot Afterglow's checkpoint proves (null for none), for quantum-strict release. */
    decidePq: (h, pq, input) => call(x.wallet_decide_pq, F.cat(pq === null ? Uint8Array.of(0) : F.cat(Uint8Array.of(1), u64(pq)), input), h),
    setStrict: (h, on) => { const rc = x.wallet_set_strict(h, on ? 1 : 0); if (rc) throw new Error(`quantum-strict refused by the core (${rc})`); },
    free: (h) => x.wallet_free(h),
    /** Falcon-512 session key `n` for (key, label, epoch): the same on every device. */
    falconKey: (key, lbl, epoch, n) => { const o = call(x.falcon_session_key, F.cat(key, lbl, u32(epoch), u32(n))); return { sk: o.slice(0, o.length - 897), pk: o.slice(o.length - 897) }; },
    /** Sign with fresh randomness `rnd` (32 bytes). */
    falconSign: (sk, rnd, msg) => call(x.falcon_sign, F.cat(sk, rnd, msg)),
    /** The prepared key a session payment carries, and the hash a grant names (of that prepared key). */
    falconPrepare: (pk) => call(x.falcon_prepare, pk),
    falconKeyHash: (pk) => call(x.falcon_key_hash, pk),
    falconMsg: (program, lbl, epoch, seq, to, lamports) => call(x.falcon_session_msg, F.cat(program, lbl, u32(epoch), u64(seq), to, u64(lamports))),
  };
  return core;
}

const u32 = (v) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, v, true); return b; };
const u64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b; };

/** Kind bytes: the part of τ after the header (see frccr-core Action::encode). */
export const kindBytes = (kind) => F.encodeKind(kind);

function parseDecision(o) {
  const dv = new DataView(o.buffer, o.byteOffset, o.byteLength); let p = 0;
  const u8 = () => o[p++], r32 = () => { const v = dv.getUint32(p, true); p += 4; return v; }, r64 = () => { const v = dv.getBigUint64(p, true); p += 8; return v; };
  const take = (n) => { const s = o.subarray(p, p + n); p += n; return s; };
  const tag = u8();
  if (tag === 0) return { done: true };
  if (tag === 1) return { wait: true };
  const d = {};
  if (u8()) d.commit = { track: u8(), i: r64(), j: r32(), digest: take(48) };
  if (u8()) {
    d.reveal = { track: u8(), i: r64(), j: r32(), secret: take(48), head: take(48) };
    const n = dv.getUint16(p, true); p += 2;
    d.reveal.path = Array.from({ length: n }, () => take(48));
    d.reveal.action = take(r32());
  }
  if (p < o.length && u8()) d.nextCommit = { track: u8(), i: r64(), j: r32(), digest: take(48) };
  return d;
}

export class WasmWallet extends Wallet {
  constructor(o) {
    super(o);
    if (!core) throw new Error('call loadCore() first');
    this.h = core.walletNew(this.key, this.lbl, this.track, F.addrBytes(F.PROGRAM), this.params);
    // quantum-strict release is decided in Rust (decide_pq); an account with the strict bit is strict there anyway
    if (this.quantumStrict) core.setStrict(this.h, true);
  }
  root(epoch, i) { return core.root(this.h, epoch, i); }
  async rawViews() {
    const v = await this.vault();
    const [{ value: acc }, slot] = await Promise.all([
      this.rpcC.getAccountInfo(v, { commitment: 'confirmed', encoding: 'base64' }).send(),
      this.rpcC.getSlot({ commitment: 'processed' }).send()]);
    if (!acc) return null;
    const latest = Buffer.from(acc.data[0], 'base64');
    const low = (rs) => rs.reduce((m, r) => (r.context.slot < m ? r.context.slot : m), rs[0].context.slot);
    if (!this.quantumStrict) {
      const rs = await Promise.all(this.finals.map((r) => r.getAccountInfo(v, { commitment: 'finalized', encoding: 'base64' }).send()));
      let fin = null;
      if (rs.every((r) => r.value) && rs.every((r) => r.value.data[0] === rs[0].value.data[0])) fin = { bytes: Buffer.from(rs[0].value.data[0], 'base64'), f: low(rs) };
      return { latest, slot, fin, pq: null };
    }
    // quantum-strict: the vault and Afterglow's checkpoint in one call per provider, so both come from the same bank;
    // the checkpoint counts only if every provider returned the same Afterglow-owned bytes (docs/QUANTUM-STRICT.md)
    const [g, rs] = await Promise.all([this.genesis(),
      Promise.all(this.finals.map((r) => r.getMultipleAccounts([v, AFTERGLOW.latest], { commitment: 'finalized', encoding: 'base64' }).send()))]);
    let fin = null, pq = null;
    if (rs.every((r) => r.value[0]) && rs.every((r) => r.value[0].data[0] === rs[0].value[0].data[0])) {
      fin = { bytes: Buffer.from(rs[0].value[0].data[0], 'base64'), f: low(rs) };
      const c0 = rs[0].value[1];
      if (c0 && rs.every((r) => r.value[1] && r.value[1].data[0] === c0.data[0] && r.value[1].owner === c0.owner)) {
        pq = parseLatest(new Uint8Array(Buffer.from(c0.data[0], 'base64')), c0.owner, g);
      }
    }
    return { latest, slot, fin, pq };
  }
  async step(req, next) {
    const views = await this.rawViews();
    if (!views) return 'waiting';
    const kb = kindBytes(req.kind);
    const input = F.cat(req.requestId, u32(kb.length), kb, u32(views.latest.length), views.latest, u64(views.slot),
      views.fin ? F.cat(Uint8Array.of(1), u32(views.fin.bytes.length), views.fin.bytes, u64(views.fin.f)) : Uint8Array.of(0),
      next ? (() => { const nk = kindBytes(next.kind); return F.cat(next.requestId, u32(nk.length), nk); })() : new Uint8Array(0));
    let d;
    try { d = parseDecision(core.decidePq(this.h, views.pq, input)); }
    catch (e) { if (String(e?.message).endsWith('error 4')) return 'no-checkpoint'; throw e; } // see wallet.mjs step
    const T = F.project(F.decodeVault(views.latest), views.slot);
    if (!d.done && T.mode !== 2) this.watch(T);
    if (d.done) return 'done';
    if (d.wait) return 'waiting';
    const vault = await this.vault();
    let out = 'waiting';
    if (d.commit) {
      const r = await send(this.rpcC, this.payer, [F.ixCommit(vault, this.payer, d.commit.track, d.commit.i, d.commit.j, d.commit.digest), ...this.fillers(T, vault, d.commit.track, d.commit.i, d.commit.j)], { also: this.sendAlso, fee: this.fee });
      if (!r.ok) { this.lastCommitErr = r.err; (this.commitErrs ??= []).push(r.err); }
      out = r.ok ? 'committed' : 'commit-failed';
    }
    if (d.reveal) {
      const R = d.reveal;
      const ix = F.ixReveal(vault, R.track, R.i, R.j, R.secret, R.head, R.path, R.action, this.remaining(req.kind), await this.voteWitnesses());
      if (this.onReveal && this.onReveal(ix, { i: Number(R.i), j: R.j, s: R.secret }) === false) return 'withheld';
      const ixs = [ix];
      if (d.nextCommit) { const C = d.nextCommit; ixs.push(F.ixCommit(vault, this.payer, C.track, C.i, C.j, C.digest)); }
      // the ordinary format when it fits, v1 when it does not (see wallet.mjs)
      const r = await send(this.rpcC, this.payer, ixs, { version: this.txVersion ?? 'auto', also: this.sendAlso, fee: this.fee });
      if (!r.ok) { this.lastRevealErr = r.err; (this.revealErrs ??= []).push(r.err); }
      out = r.ok ? 'revealed' : out;
    }
    return out;
  }
}
