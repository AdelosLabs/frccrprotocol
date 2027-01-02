#!/usr/bin/env node
// frccr: protect a Solana program's upgrade authority with a hash-only FR-CCR account.
//
//   node cli.mjs init    --name team              create keys (64-byte main + recovery) and register the account
//   node cli.mjs status  --name team              show the account
//   node cli.mjs protect <program-id> --name team --yes   hand the program's upgrade authority to the account
//   node cli.mjs upgrade <program-id> <file.so> --name team   upgrade through commit and reveal (--buffer ADDR to resume)
//   node cli.mjs release <program-id> --to KEY --name team --yes   hand the upgrade authority back (--buffer ADDR too)
//   node cli.mjs migrate --name team   grow an account made before the Falcon session fields (needed once after that upgrade)
//   node cli.mjs take <program-id> --upgrader ID --name team --yes   put the program under the upgrader (programs/upgrader)
//   node cli.mjs upgrade <program-id> <file.so> --upgrader ID --name team   approve in a reveal, then execute (works for FR-CCR itself)
//   node cli.mjs give <program-id> --upgrader ID --to KEY --name team --yes   take the program back out of the upgrader
//   node cli.mjs idl <program-id> <idl.json> --upgrader ID --name team   republish the program's IDL: approve in a reveal, then
//                                                 the upgrader's record signs the write (no ordinary key holds the program)
//   node cli.mjs enroll  --wallet id.json --phrase-words 24 --yes   before Q-day: register an FR-CCR account keyed by that
//                                                 wallet's seed and enroll the wallet's address to it (one transaction, write-once)
//   node cli.mjs rotate  --name team --yes        replace the account's keys with fresh random ones (same account, new epoch);
//                                                 with --wallet id.json, moves an enrolled account off its seed-derived keys
//
// Options: --request-id HEX (resume a request; never executes twice), --rpc URL (or FRCCR_RPC), --final-rpcs URL[,URL] (or FRCCR_FINAL_RPCS: more providers Rule D must all agree with; every commit and reveal is also broadcast through them), --cluster devnet|mainnet|localnet (bound into every credential), --payer
// keypair file (default ~/.config/solana/id.json; pays fees and deposits, holds no authority), --solana path to the
// solana CLI, --keys directory (default ~/.frccr), --tier fast|standard|vault (init and enroll; default standard). Keys are files readable only by you; keep the recovery key offline.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import zlib from 'node:zlib';
import { randomBytes } from 'node:crypto';
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, address, getProgramDerivedAddress, getAddressEncoder, AccountRole } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import * as F from './frccr.mjs';
import { send } from './wallet.mjs';
import { loadCore, WasmWallet } from './wasm-wallet.mjs';
import { ixEnroll, entryAddress, decodeEntry, ENROLL } from './enroll.mjs';
import { Wallet } from './wallet.mjs';

const argv = process.argv.slice(2);
const opt = (k, d) => { const i = argv.indexOf('--' + k); return i >= 0 ? argv[i + 1] : d; };
const flag = (k) => argv.includes('--' + k);
// One request, one id. The program refuses an id among the last 32 it executed, and the wallet stops when its finalized
// view shows the id, so a run resumed with the same --request-id never executes twice. A fresh id is a new request.
const requestIdArg = () => {
  const given = opt('request-id');
  if (given && !/^[0-9a-f]{32}$/.test(given)) die('--request-id takes 32 hex characters');
  const id = given ? Uint8Array.from(Buffer.from(given, 'hex')) : new Uint8Array(randomBytes(16));
  console.error(`request id ${Buffer.from(id).toString('hex')} (if this run stops, rerun with --request-id ${Buffer.from(id).toString('hex')})`);
  return id;
};
const pos = argv.filter((a, i) => !a.startsWith('--') && !(i > 0 && argv[i - 1].startsWith('--') && !['--yes'].includes(argv[i - 1])));
const [cmd, ...args] = pos;
const die = (m) => { console.error('frccr: ' + m); process.exit(1); };

const cluster = opt('cluster', 'devnet');
const rpcUrl = opt('rpc', process.env.FRCCR_RPC) || (cluster === 'localnet' ? 'http://127.0.0.1:8999' : null);
if (!rpcUrl) die('set --rpc or FRCCR_RPC');
// Rule D reveals only when every provider returns the same finalized account, so one honest provider is enough. With
// only one, a provider that lies about finality can make the wallet reveal while the window is still open.
const finals = [...new Set([rpcUrl, ...(opt('final-rpcs', process.env.FRCCR_FINAL_RPCS) || '').split(',').filter(Boolean)])];
if (finals.length < 2 && cluster !== 'localnet') console.error('warning: finality is read from one provider; add an independent one with --final-rpcs URL (or FRCCR_FINAL_RPCS)');
const mask = (s) => String(s).replace(/api-key=[^&\s"]+/g, 'api-key=***');
const rpc = createSolanaRpc(rpcUrl);
const keysDir = opt('keys', path.join(os.homedir(), '.frccr'));
const name = opt('name', 'default');
const payerFile = opt('payer', path.join(os.homedir(), '.config/solana/id.json'));
const solana = opt('solana', path.join(os.homedir(), '.local/share/solana/install/releases/4.4.2/solana-release/bin/solana'));
const LOADER = address('BPFLoaderUpgradeab1e11111111111111111111111');
const RENT = address('SysvarRent111111111111111111111111111111111');
const CLOCK = address('SysvarC1ock11111111111111111111111111111111');
// Parameter tiers (docs/FREEZE-ECONOMICS.md). A window of D_com slots spans at least ceil((D_com - 1) / 4) leaders,
// each of which an attacker must pay to censor the owner; deposits set the floor that survives censorship.
//   fast:     4-slot window (one leader), 0.001 SOL deposits doubling every 256 attempts to 1.024 SOL
//   standard: 8-slot window (two leaders), same deposits; 517,994 SOL per track under censorship
//   vault:    16-slot window (four leaders), 0.01 SOL doubling every 64 attempts to 40.96 SOL; about 21.2 million SOL
const TIERS = {
  fast: { a_log2: 16, m: 8, dcom: 4, drev: 150, d0: 1_000_000, g: 256, cap: 10 },
  standard: { a_log2: 16, m: 8, dcom: 8, drev: 150, d0: 1_000_000, g: 256, cap: 10 },
  vault: { a_log2: 16, m: 8, dcom: 16, drev: 150, d0: 10_000_000, g: 64, cap: 12 },
};
const tierName = opt('tier', 'standard');
if (!TIERS[tierName]) die('--tier is fast, standard or vault');
const DEFAULTS = TIERS[tierName];

const keyPath = (kind) => path.join(keysDir, `${name}.${kind}.key`);
const labelPath = () => path.join(keysDir, `${name}.label`);
const storedLabel = () => (fs.existsSync(labelPath()) ? new Uint8Array(Buffer.from(fs.readFileSync(labelPath(), 'utf8').trim(), 'hex')) : null);
const rootsPath = () => path.join(keysDir, `${name}.roots.json`);
const same = (a, b) => Buffer.from(a).equals(Buffer.from(b));
// A label is public before its account exists, and nothing on chain ties it to the roots first registered under it:
// whoever registers it first chooses the keys (docs/GUARD.md section 11). So no account is used, funded, enrolled to
// or handed a program until its tracks are shown to be on our keys: each holds the root its key gives for the
// account's epoch and that track's cell. The recovery key is kept offline, so the recovery root it gave is recorded
// (public, not a secret) when this client registers or rotates, and checked against that while the recovery track
// is unused.
const recordRecovery = (epoch, root) => fs.writeFileSync(rootsPath(), JSON.stringify({ epoch, recovery: Buffer.from(root).toString('hex') }) + '\n', { mode: 0o600 });
function checkOurs(vault, v, w, rec) {
  const taken = (which) => die(`account ${vault} is not on your ${which} key: its address was registered with someone else's keys. Do not use, fund or enroll to it; make new keys with init.`);
  if (!same(v.main.root, w.root(v.epoch, Number(v.main.i)))) taken('everyday');
  if (rec) { if (!same(v.rec.root, rec.root(v.epoch, Number(v.rec.i)))) taken('recovery'); return; }
  const r = fs.existsSync(rootsPath()) ? JSON.parse(fs.readFileSync(rootsPath(), 'utf8')) : null;
  if (r && r.epoch === v.epoch && v.rec.i === 0n) { if (r.recovery !== Buffer.from(v.rec.root).toString('hex')) taken('recovery'); return; }
  if (flag('accept-unverified-recovery')) { console.error(`warning: ${vault}'s recovery key is not checked (--accept-unverified-recovery)`); return; }
  die(`cannot check that account ${vault} is on your recovery key: put ${keyPath('recovery')} back for one run (it is checked and its root recorded), or pass --accept-unverified-recovery if you saw this client register the account`);
}
const readKey = (kind) => { const p = keyPath(kind); if (!fs.existsSync(p)) die(`no ${kind} key at ${p} (run init)`); const k = Buffer.from(fs.readFileSync(p, 'utf8').trim(), 'hex'); if (k.length === 48) die(`${p} is a 48-byte key from before the move to 512-bit keys: make a new one with init and register a new account`); if (k.length !== 64) die(`${p} is not a 64-byte key`); return new Uint8Array(k); };
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(payerFile, 'utf8'))));
await loadCore();
const cli = (...a) => {
  try { return execFileSync(solana, [...a, '-u', rpcUrl, '--keypair', payerFile], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim(); }
  catch (e) { die(`solana ${a[0]} ${a[1] ?? ''} failed: ${mask(String(e.stderr || e.stdout || e.message)).trim().split('\n').slice(-6).join(' / ')}`); }
};

// The upgrader program (programs/upgrader): one record per (program, owner) holds the upgrade authority; an approval
// (a reveal) and the upgrade (a plain transaction, anyone may send it) are separate, so the FR-CCR program can be
// upgraded by an FR-CCR account. Only the record's own address can sign for the program, so records made by others
// for the same program do nothing.
const SYSTEM = address('11111111111111111111111111111111');
const RECORD_LEN = 170n;
const meta = (a, sg, wr) => ({ address: a, pubkey: F.addrBytes(a), isSigner: sg, isWritable: wr });
const invoke = (prog, metas, data) => ({ type: 'invoke', program: F.addrBytes(prog), programAddress: prog, metas, data });
const programDataOf = async (programId) => (await getProgramDerivedAddress({ programAddress: LOADER, seeds: [getAddressEncoder().encode(programId)] }))[0];
const recordOf = async (upg, programId, owner) => (await getProgramDerivedAddress({ programAddress: upg,
  seeds: [Buffer.from('upgrader'), getAddressEncoder().encode(programId), getAddressEncoder().encode(owner)] }))[0];
// SHA-256 of the executable with trailing zeros removed: what solana-verify prints and what Execute checks
const exeHash = (file) => { const d = fs.readFileSync(file); let e = d.length; while (e > 0 && d[e - 1] === 0) e--; return sha256(d.subarray(0, e)); };
const authorityOf = (acct) => (cli('program', 'show', acct).match(/Authority: (\w+)/) || [])[1];
// the same hash, of a loader buffer as it sits on chain (37-byte header: tag, Option, authority)
async function bufferExeHash(buffer) {
  const { value } = await rpc.getAccountInfo(address(buffer), { encoding: 'base64', commitment: 'confirmed' }).send();
  if (!value || value.owner !== LOADER) die(`buffer ${buffer} is not a loader buffer`);
  const d = Buffer.from(value.data[0], 'base64').subarray(37); let e = d.length; while (e > 0 && d[e - 1] === 0) e--;
  return sha256(d.subarray(0, e));
}
// The bytes about to be approved must be the bytes that were reviewed: an ordinary key wrote the buffer, so read it back
// from chain once it is held (by the record or the account, after which no one else can change it) and compare.
async function checkBuffer(buffer, so) {
  const want = Buffer.from(exeHash(so)).toString('hex'), got = Buffer.from(await bufferExeHash(buffer)).toString('hex');
  if (got !== want) die(`buffer ${buffer} holds executable ${got}, not ${so} (${want}); nothing approved`);
  console.error(`buffer ${buffer} holds executable ${got} (matches ${so}; compare it with the verified build before going on)`);
}
// program-metadata (the IDL explorers read): canonical accounts at [program, seed], a 96-byte header, then the data
const PM = address('ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S');
const seed16 = (s) => { const b = new Uint8Array(16); b.set(Buffer.from(s)); return b; };
const IDL_FMT = [1, 2, 1, 0]; // utf8, zlib, json, direct: what program-metadata's CLI wrote on 21 December 2026
function executeIx(upg, record, programId, programData, buffer, spill) {
  const acc = (a, role) => ({ address: a, role });
  return { programAddress: upg, data: Uint8Array.of(2), accounts: [acc(record, AccountRole.WRITABLE), acc(programData, AccountRole.WRITABLE),
    acc(programId, AccountRole.WRITABLE), acc(buffer, AccountRole.WRITABLE), acc(spill, AccountRole.WRITABLE), acc(RENT, AccountRole.READONLY),
    acc(CLOCK, AccountRole.READONLY), acc(LOADER, AccountRole.READONLY)] };
}

async function account() {
  const key = readKey('main');
  const lbl = storedLabel() ?? F.label(key);
  const vault = await F.vaultAddress(lbl);
  const { value } = await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send();
  if (!value) die(`account ${vault} is not registered (run init)`);
  const raw = Buffer.from(value.data[0], 'base64');
  // an older layout: the program refuses every action (3003) until the account is grown, so say so now
  if (raw.length < F.VAULT_SPACE && cmd !== 'status') die(`account ${vault} is on an older layout (${raw.length} bytes, the program now uses ${F.VAULT_SPACE}): run \`node cli.mjs migrate --name ${name}\` first (permissionless, costs only rent)`);
  const v = F.decodeVault(raw);
  const w = new WasmWallet({ key, lbl, params: v.params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer, txVersion: 1 });
  const rec = fs.existsSync(keyPath('recovery')) ? new WasmWallet({ key: readKey('recovery'), lbl, track: F.TRACK_RECOVERY, params: v.params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer }) : null;
  checkOurs(vault, v, w, rec);
  if (rec && v.rec.i === 0n) recordRecovery(v.epoch, v.rec.root);
  return { key, lbl, vault, v, w };
}

if (cmd === 'init') {
  fs.mkdirSync(keysDir, { recursive: true, mode: 0o700 });
  for (const kind of ['main', 'recovery']) {
    if (fs.existsSync(keyPath(kind))) die(`${keyPath(kind)} already exists`);
    fs.writeFileSync(keyPath(kind), Buffer.from(randomBytes(64)).toString('hex') + '\n', { mode: 0o600 });
  }
  const params = { ...DEFAULTS, cluster: sha256(new TextEncoder().encode('solana-' + cluster)) };
  const key = readKey('main');
  const w = new WasmWallet({ key, params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer });
  const rec = new WasmWallet({ key: readKey('recovery'), labelKey: key, track: F.TRACK_RECOVERY, params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer });
  const vault = await w.vault();
  const r = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, params, w.root(0, 0), rec.root(0, 0))]);
  // read it back either way: a register that lost a race leaves an account on someone else's keys at this address
  const got = (await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  if (got) checkOurs(vault, F.decodeVault(Buffer.from(got.data[0], 'base64')), w, rec);
  if (!r.ok) die('register failed: ' + mask(r.err));
  recordRecovery(0, rec.root(0, 0));
  console.log(`account ${vault}\nkeys in ${keysDir} (${name}.main.key, ${name}.recovery.key): move the recovery key offline now`);
} else if (cmd === 'status') {
  const { vault, v } = await account();
  const t = v.mode === 1 ? v.rec : v.main;
  console.log(JSON.stringify({ account: vault, mode: ['main', 'recovery', 'frozen'][v.mode], epoch: v.epoch, cell: Number(t.i), attempt: t.j,
    window: v.openAt === F.NONE ? 'idle' : `opened at slot ${v.openAt}`, attempts_per_cell: F.attempts(v.params), tree: F.banded(v.params) ? 'banded' : 'flat',
    session: v.session && v.session.key.some((x) => x) ? { expires_slot: Number(v.session.expiresSlot), cap: Number(v.session.cap), spent: Number(v.session.spent) } : null }, null, 2));
} else if (cmd === 'protect') {
  const [prog] = args;
  if (!prog) die('usage: protect <program-id> --name NAME --yes');
  const { vault } = await account();
  if (!flag('yes')) die(`this hands the upgrade authority of ${prog} to FR-CCR account ${vault}. After it, only that account (commit and reveal with ${keyPath('main')}) can upgrade the program. Re-run with --yes.`);
  cli('program', 'set-upgrade-authority', prog, '--new-upgrade-authority', vault, '--skip-new-upgrade-authority-signer-check');
  console.log(cli('program', 'show', prog).split('\n').filter((l) => /Program Id|Authority/.test(l)).join('\n'));
} else if (cmd === 'migrate') {
  // grow a vault made under the layout before the Falcon session fields (9 bytes shorter); permissionless, rent only
  const key = readKey('main'); const lbl = storedLabel() ?? F.label(key); const vault = await F.vaultAddress(lbl);
  const { value } = await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send();
  if (!value) die(`account ${vault} is not registered`);
  const before = Buffer.from(value.data[0], 'base64').length;
  const r = await send(rpc, payer, [F.ixMigrate(vault, payer)]);
  if (!r.ok) die('migrate failed: ' + mask(r.err));
  const after = Buffer.from((await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64').length;
  console.log(`account ${vault}: ${before} -> ${after} bytes`);
} else if (cmd === 'take') {
  // move a program the account protects under the upgrader: create the record, then a reveal of SetAuthority to it
  const [prog] = args;
  if (!prog || !opt('upgrader')) die('usage: take <program-id> --upgrader UPGRADER_ID --name NAME --yes');
  const upg = address(opt('upgrader'));
  const { vault, w } = await account();
  const programId = address(prog);
  const record = await recordOf(upg, programId, vault);
  if (!flag('yes')) die(`this moves the upgrade authority of ${prog} from FR-CCR account ${vault} to upgrader record ${record}. Afterwards an upgrade is an approval from this account (a reveal) and an execution anyone can send. Re-run with --yes.`);
  const { value } = await rpc.getAccountInfo(record, { encoding: 'base64', commitment: 'confirmed' }).send();
  // lamports alone at the record address are not a record: anyone can send them. Only an account the upgrader owns,
  // at full size, is one; anything else is created (the upgrader takes a prefunded address over) or refused.
  const isRecord = (v) => v && v.owner === upg && Buffer.from(v.data[0], 'base64').length === Number(RECORD_LEN);
  if (value && !isRecord(value) && value.owner !== SYSTEM) die(`the record address ${record} belongs to ${value.owner}, not the upgrader: refusing`);
  if (!isRecord(value)) {
    const lamports = await rpc.getMinimumBalanceForRentExemption(RECORD_LEN).send();
    const data = new Uint8Array(73); data.set(F.addrBytes(programId), 1); data.set(F.addrBytes(vault), 33);
    new DataView(data.buffer).setBigUint64(65, BigInt(lamports), true);
    const ix = { programAddress: upg, data, accounts: [{ address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer },
      { address: record, role: AccountRole.WRITABLE }, { address: SYSTEM, role: AccountRole.READONLY }] };
    const c = await send(rpc, payer, [ix]);
    if (!c.ok) die('record not created: ' + mask(c.err));
    console.error(`record ${record} created`);
  }
  // never move the authority to an address that is not (yet) a record
  if (!isRecord((await rpc.getAccountInfo(record, { encoding: 'base64', commitment: 'confirmed' }).send()).value)) die(`${record} is not an upgrader record: the authority stays where it is`);
  const kind = invoke(LOADER, [meta(await programDataOf(programId), false, true), meta(vault, true, false), meta(record, false, false)], Uint8Array.of(4, 0, 0, 0));
  const r = await w.run({ requestId: requestIdArg(), kind }, { pollMs: 400 });
  if (!r.done) die('take did not complete (rerun with the same --request-id): ' + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
  console.log(cli('program', 'show', prog).split('\n').filter((l) => /Program Id|Authority/.test(l)).join('\n'));
} else if (cmd === 'execute') {
  // send the execution of an approved upgrade again (anyone may; the payer only pays the fee and receives the buffer's rent)
  const [prog] = args; const buf = opt('buffer');
  if (!prog || !opt('upgrader') || !buf) die('usage: execute <program-id> --upgrader UPGRADER_ID --buffer ADDR --name NAME');
  const upg = address(opt('upgrader'));
  const { vault } = await account();
  const programId = address(prog);
  const record = await recordOf(upg, programId, vault);
  const x = await send(rpc, payer, [executeIx(upg, record, programId, await programDataOf(programId), address(buf), payer.address)], { version: 1, cu: 600_000 });
  if (!x.ok) die('execution failed: ' + mask(x.err));
  console.log(`upgraded ${prog} through upgrader record ${record}`);
} else if (cmd === 'idl') {
  // republish a program's IDL through the upgrader: anyone stages it in a program-metadata buffer, the account approves
  // SHA-256(format || data) in a reveal, then anyone executes and the record signs SetData as the program's upgrade
  // authority. The program's authority never leaves the record. Resume with --buffer ADDR (and the same --request-id).
  const [prog, file] = args;
  if (!prog || !file || !opt('upgrader')) die('usage: idl <program-id> <idl.json> --upgrader UPGRADER_ID --name NAME [--buffer ADDR]');
  const upg = address(opt('upgrader')); const programId = address(prog);
  const { vault, w } = await account();
  const record = await recordOf(upg, programId, vault);
  if (authorityOf(prog) !== record) die(`${prog} is not held by upgrader record ${record}; run take first`);
  const enc = getAddressEncoder();
  const [metadata] = await getProgramDerivedAddress({ programAddress: PM, seeds: [enc.encode(programId), seed16('idl')] });
  const info = async (a) => (await rpc.getAccountInfo(a, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  const m = await info(metadata);
  if (!m) die(`no IDL account ${metadata} yet: publish a program's first IDL at deploy time, while the deploying key holds it, then take`);
  const text = fs.readFileSync(file); JSON.parse(text.toString('utf8'));
  const payload = zlib.deflateSync(text, { level: 9 });
  const acc = (a, role, signer) => (signer ? { address: a, role, signer } : { address: a, role });
  const tx = (ixs) => send(rpc, payer, ixs, { version: 1, cu: 600_000 });
  const lamportsFor = async (n) => BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(n)).send());
  const transfer = (to, n) => { const d = new Uint8Array(12); new DataView(d.buffer).setUint32(0, 2, true); new DataView(d.buffer).setBigUint64(4, n, true);
    return { programAddress: SYSTEM, data: d, accounts: [acc(payer.address, AccountRole.WRITABLE_SIGNER, payer), acc(to, AccountRole.WRITABLE)] }; };
  let buffer = opt('buffer') ? address(opt('buffer')) : null, holder = null;
  if (!buffer) {
    // a fresh keypair buffer (its own authority), funded for its full size, written in chunks
    holder = await generateKeyPairSigner(); buffer = holder.address;
    const alloc = { programAddress: PM, data: Uint8Array.of(7), accounts: [acc(buffer, AccountRole.WRITABLE_SIGNER, holder), acc(buffer, AccountRole.READONLY_SIGNER, holder),
      acc(PM, AccountRole.READONLY), acc(PM, AccountRole.READONLY), acc(SYSTEM, AccountRole.READONLY)] };
    const r = await tx([transfer(buffer, await lamportsFor(96 + payload.length)), alloc]);
    if (!r.ok) die('buffer allocation failed: ' + mask(r.err));
    for (let o = 0; o < payload.length; o += 900) {
      const c = payload.subarray(o, o + 900), d = new Uint8Array(5 + c.length); new DataView(d.buffer).setUint32(1, o, true); d.set(c, 5);
      const x = await tx([{ programAddress: PM, data: d, accounts: [acc(buffer, AccountRole.WRITABLE), acc(holder.address, AccountRole.READONLY_SIGNER, holder), acc(PM, AccountRole.READONLY)] }]);
      if (!x.ok) die(`buffer write at ${o} failed (${mask(x.err)}); start again without --buffer`);
    }
    console.error(`staged ${payload.length} bytes (${text.length} before zlib) in buffer ${buffer}; resume with --buffer ${buffer}`);
  }
  const b = await info(buffer);
  const staged = b && b.owner === PM ? Buffer.from(b.data[0], 'base64').subarray(96) : null;
  // resuming with --buffer: the staged bytes must inflate to this file (zlib output can differ between versions)
  if (!staged || (holder ? Buffer.compare(staged, payload) !== 0 : Buffer.compare(zlib.inflateSync(staged), text) !== 0)) die(`buffer ${buffer} does not hold ${file}`);
  const hash = sha256(Buffer.concat([Buffer.from(IDL_FMT), staged]));
  console.error(`IDL hash ${Buffer.from(hash).toString('hex')} for ${metadata}`);
  // program-metadata grows the IDL account in place, so it must already hold rent for the new size (anyone may send it)
  const need = (await lamportsFor(96 + staged.length)) - BigInt(m.lamports);
  if (need > 0n) { const r = await tx([transfer(metadata, need)]); if (!r.ok) die('funding the IDL account failed: ' + mask(r.err)); }
  const rec = Buffer.from((await info(record)).data[0], 'base64');
  const pending = rec[73] === 2 && Buffer.compare(rec.subarray(74, 106), Buffer.from(F.addrBytes(buffer))) === 0 && Buffer.compare(rec.subarray(106, 138), Buffer.from(hash)) === 0;
  const t0 = Date.now();
  if (!pending) {
    const r = await w.run({ requestId: requestIdArg(), kind: invoke(upg, [meta(vault, true, false), meta(record, false, true), meta(metadata, false, false), meta(buffer, false, false)], Uint8Array.of(5, ...hash)) }, { pollMs: 400 });
    if (!r.done) die(`approval did not complete (rerun with the same --request-id and --buffer ${buffer}): ` + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
    console.error(`approved in ${((Date.now() - t0) / 1000).toFixed(1)} s; executing`);
  } else console.error('this buffer and hash are already approved; executing');
  const x = await tx([{ programAddress: upg, data: Uint8Array.of(6, ...IDL_FMT), accounts: [acc(record, AccountRole.WRITABLE), acc(metadata, AccountRole.WRITABLE),
    acc(buffer, AccountRole.WRITABLE), acc(programId, AccountRole.READONLY), acc(await programDataOf(programId), AccountRole.READONLY), acc(PM, AccountRole.READONLY)] }]);
  if (!x.ok) die(`execution failed (${mask(x.err)}); the approval stands, so rerun with --buffer ${buffer}`);
  const after = Buffer.from((await info(metadata)).data[0], 'base64');
  const n = after.readUInt32LE(87);
  if (Buffer.compare(zlib.inflateSync(after.subarray(96, 96 + n)), text) !== 0) die('the IDL read back from chain does not match the file');
  console.log(`IDL of ${prog} written by upgrader record ${record} in ${((Date.now() - t0) / 1000).toFixed(1)} s; read back matches ${file}; execution ${x.sig || ''}`);
  if (holder) {
    // the buffer's rent back to the payer (program-metadata Close: account, authority, program, program data, destination)
    await tx([{ programAddress: PM, data: Uint8Array.of(6), accounts: [acc(buffer, AccountRole.WRITABLE), acc(holder.address, AccountRole.READONLY_SIGNER, holder),
      acc(PM, AccountRole.READONLY), acc(PM, AccountRole.READONLY), acc(payer.address, AccountRole.WRITABLE)] }]);
  }
} else if (cmd === 'give') {
  // the upgrader hands the program's authority (and a buffer's, with --buffer) to another key, approved by a reveal
  const [prog] = args; const to = opt('to');
  if (!prog || !to || !opt('upgrader')) die('usage: give <program-id> --upgrader UPGRADER_ID --to KEY [--buffer ADDR] --name NAME --yes');
  const upg = address(opt('upgrader'));
  const { vault, w } = await account();
  const programId = address(prog), newAuth = address(to);
  const record = await recordOf(upg, programId, vault);
  if (!flag('yes')) die(`this moves the upgrade authority of ${prog} from upgrader record ${record} to ${to}. Re-run with --yes.`);
  const hand = (target) => invoke(upg, [meta(vault, true, false), meta(record, false, true), meta(target, false, true), meta(newAuth, false, false), meta(LOADER, false, false)], Uint8Array.of(4));
  const items = [hand(await programDataOf(programId)), ...(opt('buffer') ? [hand(address(opt('buffer')))] : [])];
  const r = await w.run({ requestId: requestIdArg(), kind: items.length === 1 ? items[0] : { type: 'batch', items } }, { pollMs: 400 });
  if (!r.done) die('give did not complete (rerun with the same --request-id): ' + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
  console.log(cli('program', 'show', prog).split('\n').filter((l) => /Program Id|Authority/.test(l)).join('\n'));
} else if (cmd === 'release') {
  // Hand a program's upgrade authority (and optionally a buffer's) from the account to another key, through one commit
  // and reveal. Needed for the FR-CCR program itself: its own upgrade cannot run inside its own reveal, since the
  // reveal would invoke the program and pass it as writable to the loader. Setting an authority does not touch the
  // program account. Afterwards: upgrade with the other key, then `protect` again.
  const [prog] = args; const to = opt('to');
  if (!prog || !to) die('usage: release <program-id> --to PUBKEY [--buffer ADDR] --name NAME --yes');
  const { vault, w } = await account();
  if (!flag('yes')) die(`this hands the upgrade authority of ${prog} from FR-CCR account ${vault} to ${to}${opt('buffer') ? ` (and buffer ${opt('buffer')})` : ''}. Re-run with --yes.`);
  const programId = address(prog), newAuth = address(to);
  const [programData] = await getProgramDerivedAddress({ programAddress: LOADER, seeds: [getAddressEncoder().encode(programId)] });
  const setAuth = (target) => ({ type: 'invoke', program: F.addrBytes(LOADER), programAddress: LOADER,
    metas: [[target, false, true], [vault, true, false], [newAuth, false, false]].map(([a, sg, wr]) => ({ address: a, pubkey: F.addrBytes(a), isSigner: sg, isWritable: wr })),
    data: Uint8Array.of(4, 0, 0, 0) });
  const items = [setAuth(programData), ...(opt('buffer') ? [setAuth(address(opt('buffer')))] : [])];
  const kind = items.length === 1 ? items[0] : { type: 'batch', items };
  const requestId = requestIdArg();
  const r = await w.run({ requestId, kind }, { pollMs: 400 });
  if (!r.done) die('release did not complete (rerun with the same --request-id): ' + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
  console.log(cli('program', 'show', prog).split('\n').filter((l) => /Program Id|Authority/.test(l)).join('\n'));
} else if (cmd === 'upgrade') {
  const [prog, so] = args;
  if (!prog || !so) die('usage: upgrade <program-id> <file.so> --name NAME');
  const { vault, w } = await account();
  const programId = address(prog);
  if (opt('upgrader')) {
    // through the upgrader: stage the buffer under the record, approve its hash in a reveal, then execute
    const upg = address(opt('upgrader'));
    const record = await recordOf(upg, programId, vault);
    if (authorityOf(prog) !== record) die(`${prog} is not held by upgrader record ${record}; run take first`);
    const given = opt('buffer');
    const buffer = given ? address(given) : address(cli('program', 'write-buffer', so).match(/Buffer: (\w+)/)[1]);
    const held = authorityOf(buffer);
    if (held === payer.address) cli('program', 'set-buffer-authority', buffer, '--new-buffer-authority', record);
    else if (held !== record) die(`buffer ${buffer} is held by ${held}, not by the payer or the record`);
    await checkBuffer(buffer, so);
    const hash = exeHash(so);
    console.error(`buffer ${buffer} (held by record ${record}), executable hash ${Buffer.from(hash).toString('hex')}`);
    const data = new Uint8Array(65); data[0] = 1; data.set(hash, 1); data.set(F.addrBytes(payer.address), 33);
    const t0 = Date.now();
    const r = await w.run({ requestId: requestIdArg(), kind: invoke(upg, [meta(vault, true, false), meta(record, false, true), meta(buffer, false, false)], data) }, { pollMs: 400 });
    if (!r.done) die('approval did not complete (rerun with the same --request-id and --buffer): ' + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
    console.error(`approved in ${((Date.now() - t0) / 1000).toFixed(1)} s; executing`);
    const x = await send(rpc, payer, [executeIx(upg, record, programId, await programDataOf(programId), buffer, payer.address)], { version: 1, cu: 600_000 });
    if (!x.ok) die(`execution failed (${mask(x.err)}); the approval stands, so rerun: node cli.mjs execute ${prog} --upgrader ${upg} --buffer ${buffer} --name ${name}`);
    console.log(`upgraded ${prog} from ${so} in ${((Date.now() - t0) / 1000).toFixed(1)} s through upgrader record ${record} (buffer ${buffer})`);
    process.exit(0);
  }
  // A run that stops can be resumed only with the same buffer, since the committed action names it.
  const given = opt('buffer');
  const buffer = given ? address(given) : address(cli('program', 'write-buffer', so).match(/Buffer: (\w+)/)[1]);
  if (!given) cli('program', 'set-buffer-authority', buffer, '--new-buffer-authority', vault);
  if (authorityOf(buffer) !== vault) die(`buffer ${buffer} is not held by the account ${vault}`);
  await checkBuffer(buffer, so);
  console.error(`buffer ${buffer} (now held by the account; to resume, pass --buffer ${buffer} with the request id below)`);
  const [programData] = await getProgramDerivedAddress({ programAddress: LOADER, seeds: [getAddressEncoder().encode(programId)] });
  const metas = [[programData, false, true], [programId, false, true], [buffer, false, true], [payer.address, false, true],
    [RENT, false, false], [CLOCK, false, false], [vault, true, false]].map(([a, sg, wr]) => ({ address: a, pubkey: F.addrBytes(a), isSigner: sg, isWritable: wr }));
  const kind = { type: 'invoke', program: F.addrBytes(LOADER), programAddress: LOADER, metas, data: Uint8Array.of(3, 0, 0, 0) };
  const t0 = Date.now();
  const requestId = requestIdArg();
  const r = await w.run({ requestId, kind }, { pollMs: 400 });
  if (!r.done) die('upgrade did not complete (rerun with the same --request-id and --buffer): ' + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
  console.log(`upgraded ${prog} from ${so} in ${((Date.now() - t0) / 1000).toFixed(1)} s (buffer ${buffer})`);
} else if (cmd === 'enroll') {
  const file = opt('wallet');
  if (!file) die('usage: enroll --wallet <solana keypair file> --phrase-words 12|15|18|21|24|none --yes');
  // the account's keys will come from this wallet's seed, so its strength is the recovery phrase's (docs/PHYSICAL-COST.md)
  const words = opt('phrase-words');
  if (!['12', '15', '18', '21', '24', 'none'].includes(words || '')) die('say how this wallet was made: --phrase-words 12|15|18|21|24, or none for a key with no phrase');
  if (words !== '24' && words !== 'none' && !flag('accept-short-phrase')) die(`a ${words}-word phrase holds ${words * 32 / 3} bits. Keys derived from it are the one row of docs/PHYSICAL-COST.md that a large enough quantum attack could reach. Enroll anyway with --accept-short-phrase, then run rotate --wallet ${file} --name NAME to move the account to fresh random keys.`);
  const kp = Uint8Array.from(JSON.parse(fs.readFileSync(file, 'utf8')));
  const kpSigner = await createKeyPairSignerFromBytes(kp);
  const owner = kpSigner.address === payer.address ? payer : kpSigner; // one signer object per address
  const [key, rkey] = F.seedKeys(kp.subarray(0, 32));
  const params = { ...DEFAULTS, cluster: sha256(new TextEncoder().encode('solana-' + cluster)) };
  await loadCore();
  const w = new WasmWallet({ key, params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer });
  const rec = new WasmWallet({ key: rkey, labelKey: key, track: F.TRACK_RECOVERY, params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer });
  const vault = await w.vault();
  const entry = await entryAddress(owner.address);
  const have = (await rpc.getAccountInfo(entry, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  // lamports alone at the entry address are not an enrollment: anyone can send them, and the program takes such an
  // address over. Only a decodable entry owned by the enrollment program is one.
  const e = have && have.owner === ENROLL ? decodeEntry(Buffer.from(have.data[0], 'base64')) : null;
  if (e) die(`${owner.address} is already enrolled to ${e.vault} (slot ${e.slot}); entries never change`);
  if (have && have.owner !== SYSTEM) die(`the entry address ${entry} belongs to ${have.owner}, not the enrollment program: refusing`);
  if (!flag('yes')) die(`this permanently binds ${owner.address} to FR-CCR account ${vault}, whose keys come from this wallet's seed. Re-run with --yes.`);
  const ixs = [];
  // an account already at the address is enrolled to only if it is on this wallet's keys: the entry never changes
  const existing = (await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  if (existing) checkOurs(vault, F.decodeVault(Buffer.from(existing.data[0], 'base64')), w, rec);
  else ixs.push(F.ixRegister(vault, payer, w.lbl, params, w.root(0, 0), rec.root(0, 0)));
  ixs.push(await ixEnroll(owner, payer, vault, w.lbl, await rpc.getMinimumBalanceForRentExemption(112n).send()));
  const r = await send(rpc, payer, ixs, { cu: 400_000 });
  if (!r.ok) die('enroll failed: ' + mask(r.err));
  console.log(`enrolled ${owner.address} -> FR-CCR account ${vault}\nyour existing seed is the only key; the entry cannot be changed, by you or anyone`);
} else if (cmd === 'rotate') {
  // The current keys: a named account's files, or an enrolled wallet's seed-derived keys.
  const file = opt('wallet');
  let key, lbl;
  if (file) { [key] = F.seedKeys(Uint8Array.from(JSON.parse(fs.readFileSync(file, 'utf8'))).subarray(0, 32)); lbl = F.label(key); }
  else { key = readKey('main'); lbl = storedLabel() ?? F.label(key); }
  const vault = await F.vaultAddress(lbl);
  const { value } = await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send();
  if (!value) die(`account ${vault} is not registered`);
  const v = F.decodeVault(Buffer.from(value.data[0], 'base64'));
  if (v.mode !== 0) die('the account is on its recovery track; only the recovery key can rotate it now');
  // New keys are written before anything is sent and reused if this command runs again, so a crash between the
  // rotation landing and the files moving never leaves the account on keys that exist nowhere.
  fs.mkdirSync(keysDir, { recursive: true, mode: 0o700 });
  const next = (kind) => keyPath(kind) + '.next';
  for (const kind of ['main', 'recovery']) if (!fs.existsSync(next(kind))) fs.writeFileSync(next(kind), Buffer.from(randomBytes(64)).toString('hex') + '\n', { mode: 0o600 });
  fs.writeFileSync(labelPath(), Buffer.from(lbl).toString('hex') + '\n', { mode: 0o600 });
  const nk = (kind) => new Uint8Array(Buffer.from(fs.readFileSync(next(kind), 'utf8').trim(), 'hex'));
  const mk = (o) => new WasmWallet({ lbl, params: v.params, rpc: rpcUrl, finalRpcs: finals, sendRpcs: finals, payer, txVersion: 1, ...o });
  const nm = mk({ key: nk('main') }), nr = mk({ key: nk('recovery'), track: F.TRACK_RECOVERY });
  if (!flag('yes')) die(`this replaces the keys of FR-CCR account ${vault} with fresh random ones (written to ${next('main')} and ${next('recovery')}, moved into place when done). Re-run with --yes.`);
  const requestId = requestIdArg();
  const w = mk({ key });
  const r = await w.run({ requestId, kind: { type: 'rotate', mainRoot: nm.root(v.epoch + 1, 0), recRoot: nr.root(v.epoch + 1, 0) } }, { pollMs: 400 });
  if (!r.done) die('rotation did not complete (rerun the same command with the request id above): ' + mask([r.log.join('>'), w.lastCommitErr && 'commit: ' + w.lastCommitErr, w.lastRevealErr && 'reveal: ' + w.lastRevealErr, w.lastError].filter(Boolean).join(' / ')));
  for (const kind of ['main', 'recovery']) {
    if (fs.existsSync(keyPath(kind))) fs.renameSync(keyPath(kind), `${keyPath(kind)}.epoch${v.epoch}`);
    fs.renameSync(next(kind), keyPath(kind));
  }
  recordRecovery(v.epoch + 1, nr.root(v.epoch + 1, 0));
  console.log(`account ${vault} now at epoch ${v.epoch + 1} with fresh keys in ${keysDir} (${name}.main.key, ${name}.recovery.key, label ${name}.label); the old keys no longer open anything${file ? '' : `, kept as *.epoch${v.epoch}: delete them`}. Move the new recovery key offline now`);
} else {
  console.log(fs.readFileSync(new URL(import.meta.url), 'utf8').split('\n').slice(1, 15).map((l) => l.replace(/^\/\/ ?/, '')).join('\n'));
}
process.exit(0);
