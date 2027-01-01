// The program's side of quantum-strict and stake-weighted witnesses (docs/QUANTUM-STRICT.md), on a local validator
// started by scripts/strict-test.sh with two planted accounts: an Afterglow checkpoint far in the future (slot
// 10^9, so it proves any close) and an epoch-stakes table for epoch 999. Counting votes by stake cannot be isolated
// here (vote roots trail the close as long as the fallback), so that rule is tested in crates/frccr-core finality.rs.
// The wallet's own release rule is tested in quantum-strict.mjs; here each reveal's witness list is chosen by hand and
// the question is what the program accepts, and when.
import { createSolanaRpc, generateKeyPairSigner, lamports } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import http from 'node:http';
import * as F from '../frccr.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
import { Wallet as JsWallet, send, errCode, E, AFTERGLOW, STAKES } from '../wallet.mjs';
// WALLET=wasm makes every decision in the Rust core compiled to WebAssembly
const Wallet = process.env.WALLET === 'wasm' ? (await loadCore(), WasmWallet) : JsWallet;

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const cluster = sha256(new TextEncoder().encode('solana-localnet'));
const STRICT = { cluster, a_log2: F.SHAPE_STRICT | 2, m: 2, dcom: 6, drev: F.STRICT_MIN_DREV, d0: 1_000_000, g: 1, cap: 3 };
const PLAIN = { ...STRICT, a_log2: 2, drev: 120 };
const results = [];
const check = (name, ok, detail = '') => { results.push(ok); console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? '  (' + detail + ')' : ''}`); };

// the wallet's finalized reads go through a proxy that serves the checkpoint with this cluster's genesis (the planted
// one carries zeros, which the wallet rightly refuses); the program reads the planted account
let genesis;
const proxy = (port) => new Promise((ok) => {
  const srv = http.createServer(async (req, res) => {
    let body = ''; for await (const c of req) body += c;
    const call = JSON.parse(body);
    const reply = await (await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' }, body })).json();
    if (call.method === 'getMultipleAccounts' && call.params[0][1] === AFTERGLOW.latest && reply.result?.value[1]) {
      const d = Buffer.from(reply.result.value[1].data[0], 'base64'); d.set(genesis, 103);
      reply.result.value[1].data[0] = d.toString('base64');
    }
    res.setHeader('content-type', 'application/json'); res.end(JSON.stringify(reply));
  });
  srv.listen(port, '127.0.0.1', () => ok(srv));
});

async function funded(sol) {
  const s = await generateKeyPairSigner();
  await rpc.requestAirdrop(s.address, lamports(BigInt(sol * 1e9))).send();
  for (let k = 0; k < 60; k++) { if ((await rpc.getBalance(s.address, { commitment: 'confirmed' }).send()).value > 0n) return s; await sleep(300); }
  throw new Error('airdrop failed');
}
const balance = async (a) => (await rpc.getBalance(a, { commitment: 'confirmed' }).send()).value;
const slotNow = async () => BigInt(await rpc.getSlot({ commitment: 'confirmed' }).send());

async function account(params, payer, finals) {
  const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
  const w = new Wallet({ key, params, rpc: RPC, finalRpcs: finals, payer, pqWitnesses: true });
  // the lie: every finalized read is answered at confirmed, so the wallet reveals as soon as the close is confirmed.
  // On this validator finality trails by about 32 slots, and an honest reveal would always land after the program's
  // 32-slot fallback, where witnesses are not checked at all.
  w.finals = w.finals.map((r) => ({
    getAccountInfo: (x, c) => r.getAccountInfo(x, { ...c, commitment: 'confirmed' }),
    getMultipleAccounts: (x, c) => r.getMultipleAccounts(x, { ...c, commitment: 'confirmed' }),
    getGenesisHash: () => r.getGenesisHash() }));
  const rec = new Wallet({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params, rpc: RPC, finalRpcs: finals, payer });
  const vault = await w.vault();
  const r = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, params, w.root(0, 0), rec.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: 1_000_000_000n })]);
  if (!r.ok) throw new Error('register failed: ' + r.err);
  return { w, vault };
}
// one transfer with a chosen witness list; reports whether it executed, the slot it was seen done, the attempt's
// close, and the program errors the reveals met on the way
async function transfer(a, witnesses) {
  a.w.voteWitnesses = async () => witnesses;
  a.w.revealErrs = [];
  const to = (await generateKeyPairSigner()).address;
  let close = null;
  const revealAt = [];
  a.w.onReveal = () => { revealAt.push(lastSlot); return true; };
  const origStep = a.w.step.bind(a.w);
  a.w.step = async (...x) => { const s = await origStep(...x); if (close === null) { const v = F.decodeVault(Buffer.from((await rpc.getAccountInfo(a.vault, { commitment: 'confirmed', encoding: 'base64' }).send()).value.data[0], 'base64')); if (v.openAt !== F.NONE) close = v.openAt + BigInt(a.w.params.dcom); } return s; };
  const r = await a.w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 10_000_000n } }, { timeoutMs: 120_000 });
  const at = await slotNow();
  // the slot the reveal landed in: the vault's newest successful transaction after the close
  const sigs = await rpc.getSignaturesForAddress(a.vault, { limit: 10, commitment: 'confirmed' }).send();
  const landed = sigs.filter((x) => !x.err && close !== null && BigInt(x.slot) >= close).map((x) => BigInt(x.slot)).sort((x, y) => (x < y ? -1 : 1))[0] ?? null;
  // an on-chain failure reports {"Custom":N}; a failed preflight says "custom program error: 0x..."
  const code = (e) => errCode({ err: e }) ?? (/custom program error: 0x([0-9a-f]+)/i.exec(e) ? parseInt(/custom program error: 0x([0-9a-f]+)/i.exec(e)[1], 16) : 'other: ' + String(e).slice(0, 160));
  const codes = [...new Set(a.w.revealErrs.map(code))];
  if (process.env.DEBUG) console.log('  reveal calls at slots', revealAt.slice(0, 6).join(','), 'errs', JSON.stringify(a.w.revealErrs.slice(0, 2)).slice(0, 300), 'timeline', JSON.stringify(a.w.timeline));
  return { done: r.done && (await balance(to)) === 10_000_000n, at, close, landed, codes, log: r.log.join('>') };
}

let lastSlot = 0n;
setInterval(async () => { try { lastSlot = await slotNow(); } catch {} }, 300).unref();

async function main() {
  genesis = Uint8Array.from((await import('@solana/kit')).getAddressEncoder().encode(await rpc.getGenesisHash().send()));
  const srv = [await proxy(8997), await proxy(8996)];
  const finals = ['http://127.0.0.1:8997', 'http://127.0.0.1:8996'];
  const payer = await funded(20);
  const { current } = await rpc.getVoteAccounts().send();
  const vote = current[0].votePubkey;

  const s = await account(STRICT, payer, finals);
  check('Q7 a strict account makes the wallet strict by itself', s.w.quantumStrict === true);
  const a = await transfer(s, [vote]);
  const fb = a.close === null ? null : a.close + BigInt(STRICT.drev / 2);
  check('Q8 strict, early reveal with a vote witness only: refused until half the reveal phase has passed',
    a.done && a.codes.includes(E.FinalityNotProven) && a.landed !== null && a.landed >= fb, `landed ${a.landed}, close ${a.close}, fallback from ${fb}, errors ${a.codes}`);
  const b = await transfer(s, [AFTERGLOW.latest, vote]);
  check('Q9 strict, early reveal with the Afterglow checkpoint: accepted before any fallback',
    b.done && !b.codes.includes(E.FinalityNotProven) && b.landed !== null && b.landed < b.close + 32n, `landed ${b.landed}, close ${b.close}, errors ${b.codes}`);

  const p = await account(PLAIN, payer, finals);
  const stranger = (await generateKeyPairSigner()).address;
  await rpc.requestAirdrop(stranger, lamports(1_000_000n)).send(); await sleep(1500);
  const e = await transfer(p, [stranger]);
  check('Q10 an account that is none of the three kinds is refused as a witness', e.codes.includes(E.NotAVoteAccount), `errors ${e.codes}; landed ${e.landed}, close ${e.close}`);
  const c = await transfer(p, [vote]);
  check('Q11 an ordinary account still works with vote witnesses (here after the 32-slot fallback: local vote roots trail the close)', c.done, `landed ${c.landed}, close ${c.close}, errors ${c.codes}`);
  const d = await transfer(p, [AFTERGLOW.latest]);
  check('Q12 an ordinary account also accepts the checkpoint early', d.done && !d.codes.includes(E.FinalityNotProven) && d.landed < d.close + 32n,
    `landed ${d.landed}, close ${d.close}, errors ${d.codes}`);

  srv.forEach((x) => x.close());
  const pass = results.filter(Boolean).length;
  console.log(`\n${pass}/${results.length} passed (${Wallet.name})`);
  process.exit(pass === results.length ? 0 : 1);
}
main().catch((e) => { console.error(e); process.exit(1); });
