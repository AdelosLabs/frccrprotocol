// Quantum-strict release (docs/QUANTUM-STRICT.md) against a local validator.
//   ../scripts/up.sh && RPC=http://127.0.0.1:8999 node test/quantum-strict.mjs; ../scripts/down.sh
//
// A local cluster has no Afterglow, and a checkpoint cannot be planted at genesis (it must carry the genesis hash).
// So the wallet's finalized providers are two proxies in front of the validator: every call passes through, except
// that the Afterglow `Latest` account in a getMultipleAccounts reply is replaced by one the test writes, with a slot it
// controls. Everything else, the vault, finality, the program's checks, is the real chain.
import { createSolanaRpc, generateKeyPairSigner, lamports } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import http from 'node:http';
import * as F from '../frccr.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
import { Wallet as JsWallet, send, AFTERGLOW, STRICT_MIN_DREV } from '../wallet.mjs';
// WALLET=wasm makes every decision in the Rust core compiled to WebAssembly
const Wallet = process.env.WALLET === 'wasm' ? (await loadCore(), WasmWallet) : JsWallet;

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const cluster = sha256(new TextEncoder().encode('solana-localnet'));
const P = { cluster, a_log2: 2, m: 2, dcom: 6, drev: STRICT_MIN_DREV, d0: 1_000_000, g: 1, cap: 3 };
const results = [];
const check = (name, ok, detail = '') => { results.push(ok); console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? '  (' + detail + ')' : ''}`); };

// the checkpoint the proxies serve: null = no account, else { slot, owner, genesis (bytes) }
let cp = null;
const latestBytes = ({ slot, genesis }) => {
  const d = new Uint8Array(175), dv = new DataView(d.buffer);
  d.set([0xee, 0x54, 0x39, 0x5b, 0xde, 0x0a, 0xe5, 0xa7]);
  dv.setBigUint64(8, BigInt(slot), true);
  d[80] = 255;
  d.set(new TextEncoder().encode('afterglow-attestation\x02'), 81);
  d.set(genesis, 103);
  dv.setBigUint64(135, BigInt(slot), true);
  return d;
};
function proxy(port) {
  return new Promise((ok) => {
    const srv = http.createServer(async (req, res) => {
      let body = ''; for await (const c of req) body += c;
      const call = JSON.parse(body);
      const up = await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' }, body });
      const reply = await up.json();
      if (call.method === 'getMultipleAccounts' && call.params[0][1] === AFTERGLOW.latest && reply.result) {
        reply.result.value[1] = cp && { data: [Buffer.from(latestBytes(cp)).toString('base64'), 'base64'], executable: false,
          lamports: 2_000_000, owner: cp.owner ?? AFTERGLOW.program, rentEpoch: 0, space: 175 };
      }
      res.setHeader('content-type', 'application/json');
      res.end(JSON.stringify(reply));
    });
    srv.listen(port, '127.0.0.1', () => ok(srv));
  });
}

async function funded(sol) {
  const s = await generateKeyPairSigner();
  await rpc.requestAirdrop(s.address, lamports(BigInt(sol * 1e9))).send();
  for (let k = 0; k < 60; k++) { if ((await rpc.getBalance(s.address, { commitment: 'confirmed' }).send()).value > 0n) return s; await sleep(300); }
  throw new Error('airdrop failed');
}
const balance = async (a) => (await rpc.getBalance(a, { commitment: 'confirmed' }).send()).value;
const state = async (vault) => F.decodeVault(Buffer.from((await rpc.getAccountInfo(vault, { commitment: 'confirmed', encoding: 'base64' }).send()).value.data[0], 'base64'));

async function main() {
  const [s1, s2] = [await proxy(8997), await proxy(8996)];
  const finals = ['http://127.0.0.1:8997', 'http://127.0.0.1:8996'];
  const genesis = Uint8Array.from((await import('@solana/kit')).getAddressEncoder().encode(await rpc.getGenesisHash().send()));
  const payer = await funded(20);

  let threw = false;
  try { new Wallet({ key: new Uint8Array(64), params: { ...P, drev: 150 }, rpc: RPC, finalRpcs: finals, payer, quantumStrict: true }); } catch { threw = true; }
  check('Q1 quantum-strict refuses a reveal phase shorter than three checkpoints', threw);

  const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
  const w = new Wallet({ key, params: P, rpc: RPC, finalRpcs: finals, payer, quantumStrict: true });
  const rec = new Wallet({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, finalRpcs: finals, payer });
  const vault = await w.vault();
  const r0 = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, w.root(0, 0), rec.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: 2_000_000_000n })]);
  if (!r0.ok) throw new Error('register failed: ' + r0.err);

  // no checkpoint being made: the wallet neither commits (an attempt it could never release would die and be paid for
  // again) nor reveals
  const to = (await generateKeyPairSigner()).address;
  const req = { requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 30_000_000n } };
  let revealed = 0; w.onReveal = () => { revealed++; return true; };
  cp = null;
  const a = await w.run(req, { timeoutMs: 8_000 });
  const v0 = await state(vault);
  check('Q2 without a checkpoint being made the wallet neither commits nor reveals', !a.done && revealed === 0 && v0.openAt === F.NONE && a.log.includes('no-checkpoint'), a.log.join('>'));

  // a recent checkpoint, before any close: the wallet commits and the secret stays home
  cp = { slot: BigInt(await rpc.getSlot({ commitment: 'confirmed' }).send()) - 4n, genesis };
  const a2 = await w.run(req, { timeoutMs: 12_000 });
  const v1 = await state(vault);
  const close = v1.openAt + BigInt(P.dcom);
  check('Q3 with a recent checkpoint before the close it commits, and the secret stays home',
    !a2.done && revealed === 0 && v1.openAt !== F.NONE && v1.main.i === 0n && cp.slot < close, a2.log.join('>'));

  cp = { slot: close - 1n, genesis };
  const b = await w.run(req, { timeoutMs: 8_000 });
  check('Q4 a checkpoint one slot before the close releases nothing', !b.done && revealed === 0, b.log.join('>'));

  cp = { slot: close + 64n, genesis: new Uint8Array(32).fill(1) };
  const c = await w.run(req, { timeoutMs: 6_000 });
  check('Q5 a checkpoint from another cluster (genesis) releases nothing', !c.done && revealed === 0, c.log.join('>'));

  cp = { slot: close + 64n, genesis, owner: payer.address };
  const d = await w.run(req, { timeoutMs: 6_000 });
  check('Q6 a checkpoint not owned by Afterglow releases nothing', !d.done && revealed === 0, d.log.join('>'));

  // the checkpoint passes the close: the same request now completes, once
  cp = { slot: close + 64n, genesis };
  const e = await w.run(req, { timeoutMs: 60_000 });
  check('Q7 a checkpoint at or past the close releases it, and the transfer executes once', e.done && revealed === 1 && (await balance(to)) === 30_000_000n,
    `${e.log.join('>')}; close ${close}, checkpoint ${cp.slot}`);

  s1.close(); s2.close();
  const pass = results.filter(Boolean).length;
  console.log(`\n${pass}/${results.length} passed (${Wallet.name})`);
  process.exit(pass === results.length ? 0 : 1);
}
main().catch((e) => { console.error(e); process.exit(1); });
