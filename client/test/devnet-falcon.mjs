// A Falcon-512 session on devnet against the deployed program: register a throwaway account, grant a Falcon session
// with the hash-only key, pay with it, and check that a replay, a changed amount and a bent prepared key are refused.
// Run: FRCCR_RPC=<devnet url> node test/devnet-falcon.mjs   (pays from ~/.config/solana/id.json, about 0.03 SOL)
import fs from 'node:fs'; import os from 'node:os';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
const C = os.homedir() + '/frccr/client/';
const F = await import(C + 'frccr.mjs'); const { send, errCode, E } = await import(C + 'wallet.mjs');
const { loadCore, WasmWallet } = await import(C + 'wasm-wallet.mjs'); const { getTransferSolInstruction } = await import(C + 'test/system.mjs');
const core = await loadCore();
const RPC = process.env.FRCCR_RPC, rpc = createSolanaRpc(RPC);
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(os.homedir() + '/.config/solana/id.json', 'utf8'))));
console.log('payer balance SOL', Number((await rpc.getBalance(payer.address).send()).value) / 1e9);
const params = { a_log2: 16, m: 8, dcom: 4, drev: 150, d0: 1_000_000, g: 256, cap: 10, cluster: sha256(new TextEncoder().encode('solana-devnet')) };
const key = new Uint8Array(randomBytes(64)), rk = new Uint8Array(randomBytes(64));
const w = new WasmWallet({ key, params, rpc: RPC, payer, txVersion: 1 });
const rec = new WasmWallet({ key: rk, labelKey: key, track: F.TRACK_RECOVERY, params, rpc: RPC, payer });
const vault = await w.vault();
const r = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, params, w.root(0, 0), rec.root(0, 0)), getTransferSolInstruction({ source: payer, destination: vault, amount: 20_000_000n })]);
console.log('register', r.ok ? 'ok' : r.err, 'vault', vault);
let bad = 0;
const check = (name, ok, d = '') => { if (!ok) bad++; console.log(ok ? 'PASS' : 'FAIL', name, d); };
const { sk, pk } = core.falconKey(key, w.lbl, 0, 0);
const kp = core.falconPrepare(pk);
const to = (await generateKeyPairSigner()).address, toB = F.addrBytes(to), prog = F.addrBytes(F.PROGRAM);
const pay = async (seq, lamports, signed = lamports, prepared = kp) => {
  const sig = core.falconSign(sk, new Uint8Array(randomBytes(32)), core.falconMsg(prog, w.lbl, 0, seq, toB, signed));
  return { r: await send(rpc, payer, [F.ixSessionTransferFalcon(vault, to, lamports, seq, prepared, sig)], { version: 1, cu: 300_000 }), sig };
};
const now = await rpc.getSlot({ commitment: 'processed' }).send();
const t0 = Date.now();
const g = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'session_grant_falcon', pkHash: core.falconKeyHash(pk), expiresSlot: now + 4000n, cap: 3_000_000n } });
check('grant through the hash-only key', g.done, `${((Date.now() - t0) / 1000).toFixed(0)} s ${g.done ? '' : g.log.join('>')}`);
const t1 = await pay(0n, 1_000_000n);
let cu = null;
if (t1.r.ok) {
  for (let i = 0; i < 10 && cu == null; i++) {
    const tx = await rpc.getTransaction(t1.r.sig, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 1 }).send();
    cu = tx?.meta?.computeUnitsConsumed ?? null; if (cu == null) await new Promise((s) => setTimeout(s, 1000));
  }
}
check('a Falcon payment in one transaction', t1.r.ok, `${cu} CU, signature ${t1.r.sig || t1.r.err?.slice(0, 80)}`);
const rp = await send(rpc, payer, [F.ixSessionTransferFalcon(vault, to, 1_000_000n, 0n, kp, t1.sig)], { version: 1, cu: 300_000 });
check('the same signature replayed is refused', errCode(rp) === E.SessionReplay, rp.err?.slice(0, 60));
const tm = await pay(1n, 2_000_000n, 1n);
check('a relayer changing the amount is refused', errCode(tm.r) === E.BadSessionSignature, tm.r.err?.slice(0, 60));
const bent = Uint8Array.from(kp); bent[5] ^= 1;
const rb = await pay(1n, 1n, 1n, bent);
check('a prepared key one bit off is refused', errCode(rb.r) === E.NoSession, rb.r.err?.slice(0, 60));
const t2 = await pay(1n, 2_000_000n);
check('the next payment under its counter goes through', t2.r.ok, t2.r.err?.slice(0, 60));
const t3 = await pay(2n, 1n);
check('beyond the cap is refused', errCode(t3.r) === E.SessionCap, t3.r.err?.slice(0, 60));
console.log(`${7 - bad} of 7 passed`);
process.exit(bad ? 1 : 0);
