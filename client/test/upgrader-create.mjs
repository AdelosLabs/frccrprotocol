// The upgrader's Create on a local validator, without deploying anything: a record address that a stranger has sent
// lamports to must still become a record (CreateAccount alone would refuse it, so anyone could block a record for the
// rent of an empty account), and a record that exists is never created twice.
//   RPC=http://127.0.0.1:8999 UPGRADER=<program id> node test/upgrader-create.mjs
import { createSolanaRpc, generateKeyPairSigner, lamports, address, getProgramDerivedAddress, getAddressEncoder, AccountRole } from '@solana/kit';
import { send, errCode } from '../wallet.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999', rpc = createSolanaRpc(RPC);
const UPG = address(process.env.UPGRADER);
const SYSTEM = address('11111111111111111111111111111111');
const ae = getAddressEncoder(); const bytes = (a) => Uint8Array.from(ae.encode(a));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
let fail = 0;
const check = (ok, what) => { console.log(`${ok ? 'PASS' : 'FAIL'} ${what}`); if (!ok) fail++; };

const payer = await generateKeyPairSigner();
await rpc.requestAirdrop(payer.address, lamports(5_000_000_000n)).send();
while ((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);
const rent = await rpc.getMinimumBalanceForRentExemption(170n).send();
const acc = (a, role, signer) => (signer ? { address: a, role, signer } : { address: a, role });
const PROG = (await generateKeyPairSigner()).address; // Create stores the program's address; it need not exist yet
const recordOf = async (o) => (await getProgramDerivedAddress({ programAddress: UPG, seeds: [Buffer.from('upgrader'), ae.encode(PROG), ae.encode(o)] }))[0];
const create = (o, rec, r = rent) => { const d = new Uint8Array(73); d.set(bytes(PROG), 1); d.set(bytes(o), 33); new DataView(d.buffer).setBigUint64(65, BigInt(r), true);
  return { programAddress: UPG, data: d, accounts: [acc(payer.address, AccountRole.WRITABLE_SIGNER, payer), acc(rec, AccountRole.WRITABLE), acc(SYSTEM, AccountRole.READONLY)] }; };
const tip = (to, n) => { const d = new Uint8Array(12); new DataView(d.buffer).setUint32(0, 2, true); new DataView(d.buffer).setBigUint64(4, BigInt(n), true);
  return { programAddress: SYSTEM, data: d, accounts: [acc(payer.address, AccountRole.WRITABLE_SIGNER, payer), acc(to, AccountRole.WRITABLE)] }; };
const tx = (ixs) => send(rpc, payer, ixs, { version: 1, cu: 200_000 });
const info = async (a) => (await rpc.getAccountInfo(a, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
const isRecord = (v, owner) => { if (!v || v.owner !== UPG) return false; const d = Buffer.from(v.data[0], 'base64');
  return d.length === 170 && d.subarray(40, 72).equals(Buffer.from(bytes(owner))); };

const owner = await generateKeyPairSigner();
const R = await recordOf(owner.address);
check((await tx([create(owner.address, R)])).ok && isRecord(await info(R), owner.address), 'a record is created at an empty address');
check(errCode(await tx([create(owner.address, R, rent + 1n)])) === 12, 'a record cannot be created twice: AlreadyExists');
{ const o0 = (await generateKeyPairSigner()).address;
  check(errCode(await tx([create(o0, await recordOf(o0), 0n)])) === 1, 'a record with zero rent is refused (BadData), not a silent no-op'); }

// the least a stranger can send to a new address is the rent of an empty account (the runtime refuses less)
const rent0 = await rpc.getMinimumBalanceForRentExemption(0n).send();
for (const [n, what] of [[rent0, 'the rent of an empty account'], [rent + 7n, 'more than the record\'s rent']]) {
  const o = await generateKeyPairSigner();
  const RS = await recordOf(o.address);
  check((await tx([tip(RS, n)])).ok, `a stranger sends ${what} to a record address`);
  const r = await tx([create(o.address, RS)]);
  check(r.ok && isRecord(await info(RS), o.address), `the record is still created after that${r.ok ? '' : ': ' + r.err}`);
}
console.log(fail ? `${fail} failed` : 'all passed');
process.exit(fail ? 1 : 0);
