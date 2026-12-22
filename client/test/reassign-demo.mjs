// PROTOTYPE demo (docs/REASSIGNMENT.md): an existing ed25519 wallet keeps its address after "Q-day". It enrolls once,
// before a cutoff slot, naming an FR-CCR account; after the cutoff its old address moves funds through a hash-only
// commit and reveal, with no signature from the old key. Needs a validator patched with the reassignment rule and
// FR-CCR built with the `reassign-prototype` feature, plus the enrollment program:
//   FRCCR_REASSIGN_CUTOFF_SLOT=<slot> solana-test-validator ... ; RPC=... CUTOFF=<slot> node test/reassign-demo.mjs
// On an unpatched validator run with STOCK=1: the same reveal must fail (the rule does not exist there).
import { randomBytes } from 'node:crypto';
import { createSolanaRpc, generateKeyPairSigner, lamports, AccountRole } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import * as F from '../frccr.mjs';
import { send } from '../wallet.mjs';
import { WasmWallet, loadCore } from '../wasm-wallet.mjs';
import { ixEnroll, entryAddress, decodeEntry } from '../enroll.mjs';

const url = process.env.RPC || 'http://127.0.0.1:8999', rpc = createSolanaRpc(url);
const STOCK = process.env.STOCK === '1';
const CUTOFF = BigInt(process.env.CUTOFF || 0);
if (!STOCK && !CUTOFF) { console.error('set CUTOFF to the validator\'s FRCCR_REASSIGN_CUTOFF_SLOT'); process.exit(2); }
let fail = 0;
const check = (ok, what) => { console.log(`${ok ? 'PASS' : 'FAIL'} ${what}`); if (!ok) fail++; };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const slot = async () => rpc.getSlot({ commitment: 'confirmed' }).send();
const bal = async (a) => (await rpc.getBalance(a, { commitment: 'finalized' }).send()).value;
const sol = (l) => (Number(l) / 1e9).toFixed(4);
const params = { a_log2: 4, m: 8, dcom: 4, drev: 150, d0: 1_000_000, g: 256, cap: 10, cluster: sha256(new TextEncoder().encode('solana-localnet')) };

await loadCore();
const payer = await generateKeyPairSigner(); // pays fees only: a relayer, never an authority
const airdrop = async (a, n) => { await rpc.requestAirdrop(a, lamports(n)).send(); for (let k = 0; k < 60 && (await bal(a)) < n; k++) await sleep(500); };
await airdrop(payer.address, 20_000_000_000n);
const rent = await rpc.getMinimumBalanceForRentExemption(112n).send();

async function account() {
  const key = new Uint8Array(randomBytes(64)), rkey = new Uint8Array(randomBytes(64));
  const w = new WasmWallet({ key, params, rpc: url, payer, txVersion: 0 });
  const rec = new WasmWallet({ key: rkey, labelKey: key, track: F.TRACK_RECOVERY, params, rpc: url, payer });
  const vault = await w.vault();
  const r = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, params, w.root(0, 0), rec.root(0, 0))]);
  if (!r.ok) throw new Error('register: ' + r.err);
  return { w, vault };
}
// a System transfer out of `from`, signed by `from`, run by FR-CCR account `acct` after a hash-only reveal
const systemTransfer = (from, to, n, entry) => {
  const d = new Uint8Array(12); new DataView(d.buffer).setUint32(0, 2, true); new DataView(d.buffer).setBigUint64(4, BigInt(n), true);
  return { type: 'invoke', program: F.addrBytes(F.SYSTEM), programAddress: F.SYSTEM, data: d,
    metas: [{ address: from, pubkey: F.addrBytes(from), isSigner: true, isWritable: true },
            { address: to, pubkey: F.addrBytes(to), isSigner: false, isWritable: true }],
    after: [{ address: entry, role: AccountRole.READONLY }] };
};
// the program log of the latest refused transaction on an FR-CCR account: the reason a reveal was refused
const refusal = async (vault) => {
  const sigs = await rpc.getSignaturesForAddress(vault, { limit: 10, commitment: 'confirmed' }).send();
  const bad = sigs.find((x) => x.err);
  if (!bad) return '(no refused transaction found)';
  const tx = await rpc.getTransaction(bad.signature, { commitment: 'confirmed', maxSupportedTransactionVersion: 0, encoding: 'json' }).send();
  return tx.meta.logMessages.filter((l) => !l.includes('consumed') && !l.includes('invoke [') && !l.includes(' success')).slice(-4).join(' | ');
};
const run = (acct, kind, timeoutMs) => acct.w.run({ requestId: new Uint8Array(randomBytes(16)), kind }, { timeoutMs, pollMs: 400 });

// 1. before the cutoff: an everyday ed25519 wallet with 5 SOL enrolls, once, naming a new FR-CCR account
const old = await generateKeyPairSigner();
await airdrop(old.address, 5_000_000_000n);
const V = await account();
const s0 = await slot();
if (!STOCK && s0 >= CUTOFF) { console.error(`slot ${s0} is already past the cutoff ${CUTOFF}: restart with a later cutoff`); process.exit(2); }
let r = await send(rpc, payer, [await ixEnroll(old, payer, V.vault, V.w.lbl, rent)]);
const entry = await entryAddress(old.address);
const e = r.ok && decodeEntry(Buffer.from((await rpc.getAccountInfo(entry, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64'));
check(e && e.vault === V.vault, `old wallet ${old.address} enrolled to FR-CCR account ${V.vault} at slot ${e?.slot}${STOCK ? '' : `, before the cutoff ${CUTOFF}`}`);

// a second wallet that only enrolls after the cutoff, and a second FR-CCR account
const late = await generateKeyPairSigner();
await airdrop(late.address, 1_000_000_000n);
const V2 = await account();

if (!STOCK) {
  // 2. "Q-day": the cutoff slot passes. From here the old key signs nothing.
  while ((await slot()) < CUTOFF) await sleep(500);
  console.log(`cutoff ${CUTOFF} passed (slot ${await slot()}): the old key signs nothing from here on`);
  r = await send(rpc, payer, [await ixEnroll(late, payer, V2.vault, V2.w.lbl, rent)]);
  check(r.ok, 'a second wallet enrolls after the cutoff (the registry accepts it; the rule must ignore it)');
}

// 3. the old address pays 1.5 SOL to a new recipient, through a commit and reveal of FR-CCR account V only
const to = (await generateKeyPairSigner()).address;
const before = await bal(old.address);
const res = await run(V, systemTransfer(old.address, to, 1_500_000_000n, entry), STOCK ? 100_000 : 120_000);
const after = await bal(old.address), got = await bal(to);
if (STOCK) {
  check(!res.done && got === 0n, 'unpatched validator: the reveal cannot sign as the old address, nothing moves (fails closed)');
  console.log('steps: ' + res.log.join(' > ') + ' | commit errors: ' + (V.w.commitErrs?.length ?? 0) + ' | reveal error: ' + String(V.w.lastRevealErr ?? 'none sent').slice(0, 300));
  check(Boolean(V.w.lastRevealErr), 'the reveal was sent and refused (not merely never sent)');
  console.log('  log: ' + await refusal(V.vault));
} else {
  check(res.done && got === 1_500_000_000n && before - after === 1_500_000_000n,
    `the old address paid 1.5 SOL (${sol(before)} -> ${sol(after)}), recipient holds ${sol(got)}`);
  const sigs = await rpc.getSignaturesForAddress(old.address, { limit: 1, commitment: 'finalized' }).send();
  const tx = await rpc.getTransaction(sigs[0].signature, { commitment: 'finalized', maxSupportedTransactionVersion: 0, encoding: 'json' }).send();
  const signers = tx.transaction.message.accountKeys.slice(0, tx.transaction.message.header.numRequiredSignatures);
  check(!signers.includes(old.address) && signers.length === 1 && signers[0] === payer.address,
    `that transaction ${sigs[0].signature} carries one signature, the fee payer's; none from the old key`);
  const line = tx.meta.logMessages.find((l) => l.includes('reassigned:'));
  check(Boolean(line), 'the runtime logged the reassignment: ' + (line ?? '').replace('Program log: ', ''));

  // 4. refusals
  const to2 = (await generateKeyPairSigner()).address;
  const lateRes = await run(V2, systemTransfer(late.address, to2, 500_000_000n, await entryAddress(late.address)), 45_000);
  check(!lateRes.done && (await bal(to2)) === 0n && Boolean(V2.w.lastRevealErr), 'an entry made after the cutoff gives nothing: the runtime refuses to sign');
  console.log('  ' + String(V2.w.lastRevealErr ?? 'none sent').slice(0, 220));
  const to3 = (await generateKeyPairSigner()).address;
  const V3 = await account(); // a fresh account: V2's attempt is still tied up with the refused request above
  const crossRes = await run(V3, systemTransfer(old.address, to3, 500_000_000n, entry), 45_000);
  check(!crossRes.done && (await bal(to3)) === 0n && Boolean(V3.w.lastRevealErr), 'another FR-CCR account cannot sign as the old address: the entry names V, not this one');
  console.log('  ' + String(V3.w.lastRevealErr ?? 'none sent').slice(0, 220));
}
console.log(fail ? `${fail} failed` : 'all passed');
process.exit(fail ? 1 : 0);
