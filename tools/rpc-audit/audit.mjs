// RPC audit for the provider model (docs/PROVIDER-MODEL.md): how often does a provider's *finalized* answer
// turn out wrong? Outages are counted apart: an unanswered read is a liveness cost, a wrong answer is a forgery risk.
//
//   AUDIT_RPCS="helius=https://...,second=https://..." AUDIT_DIR=~/frccr-audit node tools/rpc-audit/audit.mjs
//
// Every round (AUDIT_EVERY_S, default 20 s), for each provider:
//   1. finalized slot: it must never go backwards (a provider that un-finalizes is lying, or was);
//   2. the Clock sysvar read at finalized: its slot must equal the context slot the provider claims for the read;
//   3. one finalized block, the same slot for every provider: blockhash, parent and previous blockhash must agree
//      across providers, and a slot one provider calls skipped must not hold a block at another;
//   4. a block checked an hour ago (AUDIT_RECHECK_S): its blockhash must be unchanged.
// Wrong answers go to anomalies.jsonl, every round to an hourly summary line in summary.jsonl. URLs and keys are never
// written: providers are logged by the name before '='. Only finalized data is compared: a provider lagging is not a lie.
import fs from 'node:fs';
import path from 'node:path';

const RPCS = (process.env.AUDIT_RPCS || '').split(',').filter(Boolean).map((e) => { const i = e.indexOf('='); return { name: e.slice(0, i), url: e.slice(i + 1) }; });
if (!RPCS.length || RPCS.some((r) => !r.name || !/^https?:/.test(r.url))) { console.error('set AUDIT_RPCS="name=https://...,name2=https://..."'); process.exit(1); }
const DIR = process.env.AUDIT_DIR || path.join(process.env.HOME, 'frccr-audit');
const EVERY = Number(process.env.AUDIT_EVERY_S || 20) * 1000;
const RECHECK = Number(process.env.AUDIT_RECHECK_S || 3600) * 1000;
const ROUNDS = Number(process.env.AUDIT_ROUNDS || 0); // 0 = run until stopped
fs.mkdirSync(DIR, { recursive: true });
const CLOCK = 'SysvarC1ock11111111111111111111111111111111';
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const scrub = (s) => { let t = String(s); for (const r of RPCS) t = t.split(r.url).join(r.name); return t.replace(/api-key=[^&\s"]+/g, 'api-key=***').slice(0, 300); };
const write = (f, o) => fs.appendFileSync(path.join(DIR, f), JSON.stringify({ t: new Date().toISOString(), ...o }) + '\n');

async function call(r, method, params) {
  const ctl = new AbortController(); const to = setTimeout(() => ctl.abort(), 15000);
  try {
    const res = await fetch(r.url, { method: 'POST', headers: { 'content-type': 'application/json' }, signal: ctl.signal,
      body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
    const j = await res.json();
    if (j.error) return { err: j.error.code ?? 'rpc', msg: scrub(j.error.message) };
    return { ok: j.result };
  } catch (e) { return { err: 'net', msg: scrub(e?.message || e) }; } finally { clearTimeout(to); }
}

// a slot with no block answers -32007 (skipped) or -32009 (missing in long-term storage); both mean "no block here"
const SKIPPED = new Set([-32007, -32009]);
const blockOf = (x) => x.ok ? { hash: x.ok.blockhash, parent: x.ok.parentSlot, prev: x.ok.previousBlockhash }
  : SKIPPED.has(x.err) ? { skipped: true } : null;

const last = Object.fromEntries(RPCS.map((r) => [r.name, 0]));
const pending = []; // { slot, at, views: {name: block} } to read again after RECHECK
let hour = null; let S = null;
const fresh = () => ({ rounds: 0, reads: {}, errors: {}, anomalies: {}, compared: 0, rechecked: 0 });
const bump = (o, k, n = 1) => { o[k] = (o[k] || 0) + n; };
function anomaly(kind, detail) { bump(S.anomalies, kind); write('anomalies.jsonl', { kind, ...detail }); console.log('ANOMALY', kind, JSON.stringify(detail)); }

async function round() {
  const h = new Date().toISOString().slice(0, 13);
  if (h !== hour) { if (S && S.rounds) write('summary.jsonl', { hour, providers: RPCS.map((r) => r.name), ...S }); hour = h; S = fresh(); }
  S.rounds++;
  // 1 + 2: finalized slot and the Clock sysvar at finalized
  const fin = {};
  await Promise.all(RPCS.map(async (r) => {
    const [s, c] = await Promise.all([call(r, 'getSlot', [{ commitment: 'finalized' }]),
      call(r, 'getAccountInfo', [CLOCK, { commitment: 'finalized', encoding: 'base64' }])]);
    bump(S.reads, r.name, 2);
    if (s.err) bump(S.errors, r.name); else {
      if (s.ok < last[r.name]) anomaly('finalized_went_back', { provider: r.name, from: last[r.name], to: s.ok });
      last[r.name] = Math.max(last[r.name], s.ok); fin[r.name] = s.ok;
    }
    if (c.err) bump(S.errors, r.name); else if (c.ok?.value) {
      const clockSlot = Number(Buffer.from(c.ok.value.data[0], 'base64').readBigUInt64LE(0));
      if (clockSlot !== c.ok.context.slot) anomaly('clock_vs_context', { provider: r.name, context: c.ok.context.slot, clock: clockSlot });
    }
  }));
  // 3: one finalized slot, behind every provider's finalized tip, read from all
  const tips = Object.values(fin);
  if (tips.length === RPCS.length) {
    const slot = Math.min(...tips) - 4;
    const views = {};
    await Promise.all(RPCS.map(async (r) => {
      const b = await call(r, 'getBlock', [slot, { commitment: 'finalized', transactionDetails: 'none', rewards: false, maxSupportedTransactionVersion: 1 }]);
      bump(S.reads, r.name);
      const v = blockOf(b); if (v) views[r.name] = v; else bump(S.errors, r.name);
    }));
    const names = Object.keys(views);
    if (names.length >= 2) {
      S.compared++;
      const keys = new Set(names.map((n) => JSON.stringify(views[n])));
      if (keys.size > 1) anomaly('finalized_block_disagrees', { slot, views });
    }
    if (names.length) pending.push({ slot, at: Date.now(), views });
  }
  // 4: blocks read an hour ago, read again
  while (pending.length && Date.now() - pending[0].at >= RECHECK) {
    const p = pending.shift();
    await Promise.all(Object.keys(p.views).map(async (n) => {
      const r = RPCS.find((x) => x.name === n);
      const b = await call(r, 'getBlock', [p.slot, { commitment: 'finalized', transactionDetails: 'none', rewards: false, maxSupportedTransactionVersion: 1 }]);
      bump(S.reads, n); const v = blockOf(b);
      if (!v) { bump(S.errors, n); return; }
      S.rechecked++;
      if (JSON.stringify(v) !== JSON.stringify(p.views[n])) anomaly('finalized_block_changed', { provider: n, slot: p.slot, before: p.views[n], after: v });
    }));
  }
}

console.log(`auditing ${RPCS.map((r) => r.name).join(', ')} every ${EVERY / 1000} s; writing to ${DIR}`);
process.on('SIGTERM', () => { if (S?.rounds) write('summary.jsonl', { hour, providers: RPCS.map((r) => r.name), ...S, partial: true }); process.exit(0); });
for (let k = 0; !ROUNDS || k < ROUNDS; k++) {
  const t0 = Date.now();
  try { await round(); } catch (e) { console.log('round failed', scrub(e?.message || e)); }
  if (ROUNDS && k === ROUNDS - 1) { write('summary.jsonl', { hour, providers: RPCS.map((r) => r.name), ...S, partial: true }); break; }
  await sleep(Math.max(0, EVERY - (Date.now() - t0)));
}
