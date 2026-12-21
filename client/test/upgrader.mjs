// The upgrader program's checks, on a local validator, with a plain-key owner so each refusal is driven directly.
// The FR-CCR route (approval inside a reveal, on the FR-CCR program itself) is scripts/upgrader-test.sh.
//   RPC=http://127.0.0.1:8999 UPGRADER=<program id> node test/upgrader.mjs
import { createSolanaRpc, generateKeyPairSigner, lamports, address, getProgramDerivedAddress, getAddressEncoder, AccountRole } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { send, errCode } from '../wallet.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999', rpc = createSolanaRpc(RPC);
const UPG = address(process.env.UPGRADER);
const ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../..');
const B = path.join(os.homedir(), '.local/share/solana/install/releases/4.4.2/solana-release/bin');
const LOADER = address('BPFLoaderUpgradeab1e11111111111111111111111');
const SYSTEM = address('11111111111111111111111111111111');
const RENT = address('SysvarRent111111111111111111111111111111111'), CLOCK = address('SysvarC1ock11111111111111111111111111111111');
const ae = getAddressEncoder(); const bytes = (a) => Uint8Array.from(ae.encode(a));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
let pass = 0, fail = 0;
const check = (ok, what) => { console.log(`${ok ? 'PASS' : 'FAIL'} ${what}`); ok ? pass++ : fail++; };

const T = fs.mkdtempSync(path.join(os.tmpdir(), 'upg-'));
const payerFile = path.join(T, 'payer.json');
execFileSync(path.join(B, 'solana-keygen'), ['new', '--no-bip39-passphrase', '--silent', '-o', payerFile]);
const { createKeyPairSignerFromBytes } = await import('@solana/kit');
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(payerFile, 'utf8'))));
await rpc.requestAirdrop(payer.address, lamports(20_000_000_000n)).send();
while ((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);
const sol = (...a) => execFileSync(path.join(B, 'solana'), [...a, '-u', RPC, '--keypair', payerFile], { encoding: 'utf8', cwd: ROOT, stdio: ['ignore', 'pipe', 'pipe'] });

// a fresh demo program each run, so the test never depends on earlier state
const progKey = path.join(T, 'prog.json');
execFileSync(path.join(B, 'solana-keygen'), ['new', '--no-bip39-passphrase', '--silent', '-o', progKey]);
sol('program', 'deploy', 'target/demo/v1.so', '--program-id', progKey);
const PROG = address(execFileSync(path.join(B, 'solana-keygen'), ['pubkey', progKey], { encoding: 'utf8' }).trim());
const [PDATA] = await getProgramDerivedAddress({ programAddress: LOADER, seeds: [ae.encode(PROG)] });
const lastDeployed = () => sol('program', 'show', PROG).match(/Last Deployed In Slot: (\d+)/)[1];
const authority = (a) => (sol('program', 'show', a).match(/Authority: (\w+)/) || [])[1];

const owner = await generateKeyPairSigner(), stranger = await generateKeyPairSigner(), attacker = await generateKeyPairSigner();
const recordOf = async (o) => (await getProgramDerivedAddress({ programAddress: UPG, seeds: [Buffer.from('upgrader'), ae.encode(PROG), ae.encode(o)] }))[0];
const R = await recordOf(owner.address), RA = await recordOf(attacker.address);
const rent = await rpc.getMinimumBalanceForRentExemption(170n).send();
const acc = (a, role, signer) => (signer ? { address: a, role, signer } : { address: a, role });
const create = (o, rec) => { const d = new Uint8Array(73); d.set(bytes(PROG), 1); d.set(bytes(o), 33); new DataView(d.buffer).setBigUint64(65, BigInt(rent), true);
  return { programAddress: UPG, data: d, accounts: [acc(payer.address, AccountRole.WRITABLE_SIGNER, payer), acc(rec, AccountRole.WRITABLE), acc(SYSTEM, AccountRole.READONLY)] }; };
const approve = (signer, rec, buf, hash, spill) => { const d = new Uint8Array(65); d[0] = 1; d.set(hash, 1); d.set(bytes(spill), 33);
  return { programAddress: UPG, data: d, accounts: [acc(signer.address, AccountRole.READONLY_SIGNER, signer), acc(rec, AccountRole.WRITABLE), acc(buf, AccountRole.READONLY)] }; };
const execute = (rec, buf, spill) => ({ programAddress: UPG, data: Uint8Array.of(2), accounts: [acc(rec, AccountRole.WRITABLE), acc(PDATA, AccountRole.WRITABLE),
  acc(PROG, AccountRole.WRITABLE), acc(buf, AccountRole.WRITABLE), acc(spill, AccountRole.WRITABLE), acc(RENT, AccountRole.READONLY), acc(CLOCK, AccountRole.READONLY), acc(LOADER, AccountRole.READONLY)] });
const cancel = (signer, rec) => ({ programAddress: UPG, data: Uint8Array.of(3), accounts: [acc(signer.address, AccountRole.READONLY_SIGNER, signer), acc(rec, AccountRole.WRITABLE)] });
const handover = (signer, rec, target, to) => ({ programAddress: UPG, data: Uint8Array.of(4), accounts: [acc(signer.address, AccountRole.READONLY_SIGNER, signer),
  acc(rec, AccountRole.WRITABLE), acc(target, AccountRole.WRITABLE), acc(to, AccountRole.READONLY), acc(LOADER, AccountRole.READONLY)] });
const tx = (ixs) => send(rpc, payer, ixs, { version: 1, cu: 600_000 });
const exeHash = (file) => { const d = fs.readFileSync(path.join(ROOT, file)); let e = d.length; while (e > 0 && d[e - 1] === 0) e--; return sha256(d.subarray(0, e)); };
const buffer = (file, holder) => { const b = address(sol('program', 'write-buffer', file).match(/Buffer: (\w+)/)[1]); if (holder) sol('program', 'set-buffer-authority', b, '--new-buffer-authority', holder); return b; };
const H2 = exeHash('target/demo/v2.so');

check((await tx([create(owner.address, R)])).ok, 'anyone can create a record (it holds nothing yet)');
// (a different rent figure, so the second transaction is not byte-identical to the first and deduplicated)
const again = create(owner.address, R); new DataView(again.data.buffer).setBigUint64(65, BigInt(rent) + 1n, true);
check(errCode(await tx([again])) === 12, 'a record cannot be created twice: AlreadyExists');
// a stranger cannot block a record by sending lamports to its predictable address first
{ const RS = await recordOf(stranger.address); const d = new Uint8Array(12); new DataView(d.buffer).setUint32(0, 2, true); new DataView(d.buffer).setBigUint64(4, BigInt(await rpc.getMinimumBalanceForRentExemption(0n).send()), true);
  check((await tx([{ programAddress: SYSTEM, data: d, accounts: [acc(payer.address, AccountRole.WRITABLE_SIGNER, payer), acc(RS, AccountRole.WRITABLE)] }])).ok, 'a stranger sends the rent of an empty account to a record address');
  check((await tx([create(stranger.address, RS)])).ok, 'the record is still created after that');
  const info = (await rpc.getAccountInfo(RS, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  check(info && info.owner === UPG && Buffer.from(info.data[0], 'base64').length === 170, 'it belongs to the upgrader, at full size'); }
sol('program', 'set-upgrade-authority', PROG, '--new-upgrade-authority', R, '--skip-new-upgrade-authority-signer-check');
check(authority(PROG) === R, 'the program is held by the record');
const v0 = lastDeployed();
const buf = buffer('target/demo/v2.so', R);
check(errCode(await tx([execute(R, buf, payer.address)])) === 6, 'execute before any approval: NotApproved');
check(errCode(await tx([approve(stranger, R, buf, H2, payer.address)])) === 4, 'approval signed by someone else: NotOwner');
const loose = buffer('target/demo/v2.so', null);
check(errCode(await tx([approve(owner, R, loose, H2, payer.address)])) === 5, 'approving a buffer the record does not hold: BufferNotHeld');
check((await tx([approve(owner, R, buf, new Uint8Array(32).fill(7), payer.address)])).ok, 'approve with a wrong hash (accepted, checked at execution)');
check(errCode(await tx([execute(R, buf, payer.address)])) === 10, 'execute against a wrong hash: HashMismatch');
check((await tx([approve(owner, R, buf, H2, payer.address)])).ok, 'approve the right hash');
check(errCode(await tx([execute(R, buf, stranger.address)])) === 8, 'execute paying the buffer to another account: WrongSpill');
check((await tx([cancel(owner, R)])).ok && errCode(await tx([execute(R, buf, payer.address)])) === 6, 'cancel clears the approval');

// an attacker makes a record for the same program, gives it their own buffer and approves it: the loader refuses
check((await tx([create(attacker.address, RA)])).ok, 'attacker creates their own record for the same program');
const evil = buffer('target/demo/v1.so', RA);
check((await tx([approve(attacker, RA, evil, exeHash('target/demo/v1.so'), payer.address)])).ok, 'attacker approves their own buffer in their own record');
const ev = await tx([execute(RA, evil, payer.address)]);
check(!ev.ok && lastDeployed() === v0, `attacker's execution is refused by the loader, program unchanged (${String(ev.err).slice(0, 60)})`);

check((await tx([approve(owner, R, buf, H2, payer.address)])).ok, 'owner approves again');
const before = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
const ok = await tx([execute(R, buf, payer.address)]);
await sleep(500);
check(ok.ok && lastDeployed() !== v0, 'execute upgrades the program');
check((await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value > before, 'the buffer rent went to the approved spill account');
check(authority(PROG) === R, 'the record still holds the program after the upgrade');
check(errCode(await tx([execute(R, buf, payer.address)])) === 6, 'the approval is used up: a second execution is NotApproved');
check(errCode(await tx([handover(stranger, R, PDATA, stranger.address)])) === 4, 'handover by someone else: NotOwner');
check((await tx([handover(owner, R, PDATA, owner.address)])).ok && authority(PROG) === owner.address, 'the owner hands the program back out');
console.log(`${pass} passed, ${fail} failed`);
fs.rmSync(T, { recursive: true, force: true });
process.exit(fail ? 1 : 0);
