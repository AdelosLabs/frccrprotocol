// Enrollment on a local validator: an Ed25519 wallet enrolls an FR-CCR account derived from its own seed, in the
// same transaction that registers it; the entry is write-once, needs the wallet's signature and a matching vault.
// Run: EXTRA_ARGS="--bpf-program 7NhXhuVfq7ooSXV5MEauByyuex32NLQesgNixv6gV9TV target/deploy/frccr_enroll.so" scripts/localnet.sh
import { randomBytes } from 'node:crypto';
import { createSolanaRpc, createKeyPairSignerFromPrivateKeyBytes, generateKeyPairSigner, lamports } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import * as F from './frccr.mjs';
import { send, errCode } from './wallet.mjs';
import { WasmWallet, loadCore } from './wasm-wallet.mjs';
import { ixEnroll, entryAddress, decodeEntry } from './enroll.mjs';

const url = 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(url);
const ok = (c, m) => { if (!c) { console.error('FAIL ' + m); process.exit(1); } console.log('ok   ' + m); };
const params = { a_log2: 4, m: 8, dcom: 4, drev: 150, d0: 1_000_000, g: 256, cap: 10, cluster: sha256(new TextEncoder().encode('solana-localnet')) };

await loadCore();
const payer = await generateKeyPairSigner();
await rpc.requestAirdrop(payer.address, lamports(10_000_000_000n)).send();
for (let k = 0; k < 40 && (await rpc.getBalance(payer.address).send()).value === 0n; k++) await new Promise((r) => setTimeout(r, 250));
const rent = (await rpc.getMinimumBalanceForRentExemption(112n).send());

async function account(key, rkey) {
  const w = new WasmWallet({ key, params, rpc: url, payer });
  const rec = new WasmWallet({ key: rkey, labelKey: key, track: F.TRACK_RECOVERY, params, rpc: url, payer });
  return { w, rec, vault: await w.vault() };
}
const reg = (a) => F.ixRegister(a.vault, payer, a.w.lbl, params, a.w.root(0, 0), a.rec.root(0, 0));
const read = async (addr) => (await rpc.getAccountInfo(addr, { encoding: 'base64', commitment: 'confirmed' }).send()).value;

// an existing Ed25519 wallet, and FR-CCR keys from its seed
const seed = new Uint8Array(randomBytes(32));
const owner = await createKeyPairSignerFromPrivateKeyBytes(seed);
const [mk, rk] = F.seedKeys(seed);
const A = await account(mk, rk);

let r = await send(rpc, payer, [reg(A), await ixEnroll(owner, payer, A.vault, A.w.lbl, rent)], { cu: 400_000 });
ok(r.ok, 'register and enroll in one transaction' + (r.ok ? '' : ': ' + r.err));
const e = decodeEntry(Buffer.from((await read(await entryAddress(owner.address))).data[0], 'base64'));
ok(e && e.owner === owner.address && F.eq(e.label, A.w.lbl) && e.vault === A.vault && e.slot > 0n, `entry binds ${owner.address.slice(0, 6)}.. to ${A.vault.slice(0, 6)}.. at slot ${e?.slot}`);

// write-once: the same address cannot point anywhere else, even with its own signature
const B = await account(new Uint8Array(randomBytes(64)), new Uint8Array(randomBytes(64)));
ok((await send(rpc, payer, [reg(B)])).ok, 'a second account registered');
r = await send(rpc, payer, [await ixEnroll(owner, payer, B.vault, B.w.lbl, rent)]);
ok(!r.ok && errCode(r) === 8, 'a second enrollment for the same address is refused (AlreadyEnrolled)');

// the Ed25519 address must sign
const other = await generateKeyPairSigner();
r = await send(rpc, payer, [await ixEnroll(other, payer, B.vault, B.w.lbl, rent, { sign: false })]);
ok(!r.ok && errCode(r) === 2, 'an enrollment the address did not sign is refused (NotSigner)');

// the vault must be an FR-CCR vault holding that label
r = await send(rpc, payer, [await ixEnroll(other, payer, B.vault, A.w.lbl, rent)]);
ok(!r.ok && errCode(r) === 5, 'a label that is not the vault\'s is refused (LabelMismatch)');
r = await send(rpc, payer, [await ixEnroll(other, payer, payer.address, B.w.lbl, rent)]);
ok(!r.ok && errCode(r) === 4, 'an account that is not an FR-CCR vault is refused (NotAVault)');

// a hardware-wallet style enrollment: fresh FR-CCR keys, the device only signs
r = await send(rpc, payer, [await ixEnroll(other, payer, B.vault, B.w.lbl, rent)]);
ok(r.ok, 'an address enrolls an account with keys not derived from its seed');
const tx = await rpc.getTransaction(r.sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 }).send();
console.log(`enrollment alone: ${tx.meta.computeUnitsConsumed} compute units, one transaction, 112 byte entry`);
