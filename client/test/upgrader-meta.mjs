// The upgrader writes a program's IDL itself: the record, as the program's upgrade authority, signs program-metadata's
// SetData, so no ordinary key ever holds the program to publish an IDL. Runs its own local validator with everything
// preloaded (no deploys): the upgrader, program-metadata as dumped from devnet, a program whose upgrade authority is
// already the record, its canonical IDL account, and staged buffers.
//   UPGRADER_SO=<frccr_upgrader.so> PM_SO=<program-metadata .so> node test/upgrader-meta.mjs
import { createSolanaRpc, generateKeyPairSigner, lamports, address, getProgramDerivedAddress, getAddressEncoder, AccountRole, createKeyPairSignerFromBytes } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { execFileSync, spawn } from 'node:child_process';
import fs from 'node:fs'; import os from 'node:os'; import path from 'node:path';
import { send, errCode } from '../wallet.mjs';

const ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../..');
const B = path.join(os.homedir(), '.local/share/solana/install/releases/4.4.2/solana-release/bin');
const UPG_SO = process.env.UPGRADER_SO || path.join(ROOT, 'programs/upgrader/target/deploy/frccr_upgrader.so');
const PM_SO = process.env.PM_SO; if (!PM_SO) throw new Error('PM_SO: solana program dump ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S pm.so');
const PROG_SO = path.join(ROOT, 'target/deploy/frccr_enroll.so');
const PM = address('ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S'), LOADER = address('BPFLoaderUpgradeab1e11111111111111111111111');
const RENT = address('SysvarRent111111111111111111111111111111111'), CLOCK = address('SysvarC1ock11111111111111111111111111111111');
const ae = getAddressEncoder(); const bytes = (a) => Uint8Array.from(ae.encode(a));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
let pass = 0, fail = 0; const check = (ok, what) => { console.log(`${ok ? 'PASS' : 'FAIL'} ${what}`); ok ? pass++ : fail++; };
const T = fs.mkdtempSync(path.join(os.tmpdir(), 'upgmeta-'));
const key = async () => { const f = path.join(T, Math.random().toString(36).slice(2) + '.json'); execFileSync(path.join(B, 'solana-keygen'), ['new', '--no-bip39-passphrase', '--silent', '-o', f]);
  return createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(f, 'utf8')))); };

const payer = await key(), owner = await key(), stranger = await key(), bufAuth = await key();
const UPG = (await key()).address, PROG = (await key()).address, OTHER = (await key()).address;
const [R] = await getProgramDerivedAddress({ programAddress: UPG, seeds: [Buffer.from('upgrader'), ae.encode(PROG), ae.encode(owner.address)] });
const [PDATA] = await getProgramDerivedAddress({ programAddress: LOADER, seeds: [ae.encode(PROG)] });
const seed16 = (s) => { const b = new Uint8Array(16); b.set(Buffer.from(s)); return b; };
const [META] = await getProgramDerivedAddress({ programAddress: PM, seeds: [ae.encode(PROG), seed16('idl')] });
const [META_OTHER] = await getProgramDerivedAddress({ programAddress: PM, seeds: [ae.encode(OTHER), seed16('idl')] });

// program-metadata's 96-byte header: disc | program | authority | mutable | canonical | seed | enc comp fmt src | len u32 | pad
const metaAccount = (program, payload) => { const d = new Uint8Array(96 + payload.length); d[0] = 2; d.set(bytes(program), 1); d[65] = 1; d[66] = 1; d.set(seed16('idl'), 67);
  d[83] = 1; d[85] = 1; new DataView(d.buffer).setUint32(87, payload.length, true); d.set(payload, 96); return d; };
const bufferAccount = (payload) => { const d = new Uint8Array(96 + payload.length); d[0] = 1; d.set(bytes(PROG), 1); d.set(bytes(bufAuth.address), 33); d.set(payload, 96); return d; };
const OLD = Buffer.from('{"name":"old"}'), NEW = Buffer.from(JSON.stringify({ name: 'new', instructions: [{ name: 'veto' }], pad: 'x'.repeat(900) }));
const acctFile = (pubkey, owner, data, lam = 1_000_000_000) => { const f = path.join(T, pubkey + '.json');
  fs.writeFileSync(f, JSON.stringify({ pubkey, account: { lamports: lam, data: [Buffer.from(data).toString('base64'), 'base64'], owner, executable: false, rentEpoch: 0, space: data.length } })); return ['--account', pubkey, f]; };
const BUF = (await key()).address, BUF2 = (await key()).address, LBUF = (await key()).address;
// a loader buffer the record holds, for an upgrade approval: [1,0,0,0] Buffer, Some(record), then an executable
const elf = fs.readFileSync(PROG_SO); const lb = new Uint8Array(37 + elf.length); lb[0] = 1; lb[4] = 1; lb.set(bytes(R), 5); lb.set(elf, 37);

const args = ['--reset', '--quiet', '--ledger', path.join(T, 'ledger'), '--rpc-port', '8999', '--faucet-port', '9911', '--bind-address', '127.0.0.1',
  '--upgradeable-program', UPG, UPG_SO, 'none', '--upgradeable-program', PROG, PROG_SO, R, '--bpf-program', PM, PM_SO,
  ...acctFile(META, PM, metaAccount(PROG, OLD)), ...acctFile(META_OTHER, PM, metaAccount(OTHER, OLD)),
  ...acctFile(BUF, PM, bufferAccount(NEW)), ...acctFile(BUF2, PM, bufferAccount(NEW)), ...acctFile(LBUF, LOADER, lb, 10_000_000_000)];
const val = spawn(path.join(B, 'solana-test-validator'), args, { stdio: 'ignore' });
const rpc = createSolanaRpc('http://127.0.0.1:8999');
try {
  for (let i = 0; ; i++) { try { await rpc.getHealth().send(); break; } catch { if (i > 120) throw new Error('validator did not start'); await sleep(500); } }
  await rpc.requestAirdrop(payer.address, lamports(10_000_000_000n)).send();
  while ((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);

  const acc = (a, role, signer) => (signer ? { address: a, role, signer } : { address: a, role });
  const tx = (ixs) => send(rpc, payer, ixs, { version: 1, cu: 600_000 });
  const rent = await rpc.getMinimumBalanceForRentExemption(170n).send();
  const create = () => { const d = new Uint8Array(73); d.set(bytes(PROG), 1); d.set(bytes(owner.address), 33); new DataView(d.buffer).setBigUint64(65, BigInt(rent), true);
    return { programAddress: UPG, data: d, accounts: [acc(payer.address, AccountRole.WRITABLE_SIGNER, payer), acc(R, AccountRole.WRITABLE), acc(address('11111111111111111111111111111111'), AccountRole.READONLY)] }; };
  const approveMeta = (signer, meta, buf, hash) => { const d = new Uint8Array(33); d[0] = 5; d.set(hash, 1);
    return { programAddress: UPG, data: d, accounts: [acc(signer.address, AccountRole.READONLY_SIGNER, signer), acc(R, AccountRole.WRITABLE), acc(meta, AccountRole.READONLY), acc(buf, AccountRole.READONLY)] }; };
  const executeMeta = (meta, buf, fmt) => ({ programAddress: UPG, data: Uint8Array.of(6, ...fmt), accounts: [acc(R, AccountRole.WRITABLE), acc(meta, AccountRole.WRITABLE),
    acc(buf, AccountRole.WRITABLE), acc(PROG, AccountRole.READONLY), acc(PDATA, AccountRole.READONLY), acc(PM, AccountRole.READONLY)] });
  const approveUpgrade = (buf, hash) => { const d = new Uint8Array(65); d[0] = 1; d.set(hash, 1); d.set(bytes(payer.address), 33);
    return { programAddress: UPG, data: d, accounts: [acc(owner.address, AccountRole.READONLY_SIGNER, owner), acc(R, AccountRole.WRITABLE), acc(buf, AccountRole.READONLY)] }; };
  const executeUpgrade = (buf) => ({ programAddress: UPG, data: Uint8Array.of(2), accounts: [acc(R, AccountRole.WRITABLE), acc(PDATA, AccountRole.WRITABLE),
    acc(PROG, AccountRole.WRITABLE), acc(buf, AccountRole.WRITABLE), acc(payer.address, AccountRole.WRITABLE), acc(RENT, AccountRole.READONLY), acc(CLOCK, AccountRole.READONLY), acc(LOADER, AccountRole.READONLY)] });
  const FMT = [1, 0, 1, 0]; // utf8, no compression, json, direct
  const mhash = (fmt, payload) => sha256(Buffer.concat([Buffer.from(fmt), payload]));
  const readMeta = async (a) => Buffer.from((await rpc.getAccountInfo(a, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64');
  // program-metadata Write (0): offset u32 then bytes, signed by the buffer's authority; source buffer "none" = PM's id
  const write = (buf, offset, data) => { const d = new Uint8Array(5 + data.length); d[0] = 0; new DataView(d.buffer).setUint32(1, offset, true); d.set(data, 5);
    return { programAddress: PM, data: d, accounts: [acc(buf, AccountRole.WRITABLE), acc(bufAuth.address, AccountRole.READONLY_SIGNER, bufAuth), acc(PM, AccountRole.READONLY)] }; };
  // program-metadata SetData (3) sent directly by an ordinary key
  const setDataBy = (signer) => ({ programAddress: PM, data: Uint8Array.of(3, ...FMT), accounts: [acc(META, AccountRole.WRITABLE), acc(signer.address, AccountRole.READONLY_SIGNER, signer),
    acc(BUF, AccountRole.WRITABLE), acc(PROG, AccountRole.READONLY), acc(PDATA, AccountRole.READONLY)] });

  check((await tx([create()])).ok, 'record created; the program\'s upgrade authority is already the record');
  const direct = await tx([setDataBy(payer)]);
  check(!direct.ok && /IncorrectAuthority/.test(direct.err), 'an ordinary key cannot write the IDL: IncorrectAuthority');
  check(errCode(await tx([executeMeta(META, BUF, FMT)])) === 6, 'execute before any approval: NotApproved');
  check(errCode(await tx([approveMeta(stranger, META, BUF, mhash(FMT, NEW))])) === 4, 'approval signed by someone else: NotOwner');
  check(errCode(await tx([approveMeta(owner, META_OTHER, BUF, mhash(FMT, NEW))])) === 13, 'approving another program\'s IDL account: BadMetadata');
  check(errCode(await tx([approveMeta(owner, META, LBUF, mhash(FMT, NEW))])) === 7, 'approving a buffer program-metadata does not own: WrongBuffer');

  check((await tx([approveMeta(owner, META, BUF, mhash(FMT, NEW))])).ok, 'owner approves the IDL bytes and format by hash');
  check(errCode(await tx([executeUpgrade(LBUF)])) === 6, 'an IDL approval cannot be spent as an upgrade: NotApproved');
  check(errCode(await tx([executeMeta(META, BUF2, FMT)])) === 7, 'execute with another buffer: WrongBuffer');
  check(errCode(await tx([executeMeta(META_OTHER, BUF, FMT)])) === 14, 'execute against another IDL account: WrongMetadata');
  check(errCode(await tx([executeMeta(META, BUF, [3, 0, 1, 0])])) === 10, 'execute with a format other than the approved one: HashMismatch');
  check((await tx([write(BUF, 10, Buffer.from('EVIL'))])).ok, 'the buffer\'s holder changes the bytes after the approval');
  check(errCode(await tx([executeMeta(META, BUF, FMT)])) === 10, 'execute over changed bytes: HashMismatch');
  check((await tx([write(BUF, 10, NEW.subarray(10, 14))])).ok, 'bytes put back');

  const ok = await tx([executeMeta(META, BUF, FMT)]);
  check(ok.ok, 'anyone sends the execution; the record signs SetData');
  const m = await readMeta(META);
  check(Buffer.compare(m.subarray(96), NEW) === 0 && new DataView(m.buffer, m.byteOffset).getUint32(87, true) === NEW.length, 'the IDL on chain is exactly the approved bytes');
  check(m[83] === 1 && m[84] === 0 && m[85] === 1 && m[86] === 0 && m[65] === 1 && m.subarray(33, 65).every((x) => x === 0), 'format as approved; still mutable, still no separate authority');
  check(errCode(await tx([executeMeta(META, BUF, FMT)])) === 6, 'the approval is used up: NotApproved');

  const elfHash = (() => { let e = elf.length; while (e > 0 && elf[e - 1] === 0) e--; return sha256(elf.subarray(0, e)); })();
  check((await tx([approveUpgrade(LBUF, elfHash)])).ok, 'an upgrade approval');
  check(errCode(await tx([executeMeta(META, BUF, FMT)])) === 6, 'an upgrade approval cannot be spent as an IDL write: NotApproved');
  check((await tx([executeUpgrade(LBUF)])).ok, 'the upgrade path still works: the same approval upgrades the program');
  const info = (await rpc.getAccountInfo(PROG, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  check(info.executable, 'the program itself was never touched by the IDL path');
} finally {
  val.kill(); fs.rmSync(T, { recursive: true, force: true });
}
console.log(`\n${pass} passed, ${fail} failed`); process.exit(fail ? 1 : 0);
