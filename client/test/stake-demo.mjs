// Stake-authority demo: an existing stake account hands its stake and withdraw authority to an FR-CCR account, as
// the Anza post suggests for post-quantum staking. After that the Ed25519 key that created it has no power, and the
// account delegates, deactivates and withdraws only through hash-only commits and reveals.
//   RPC=http://127.0.0.1:8999 node test/stake-demo.mjs      (local validator, CLI on PATH)
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { createSolanaRpc, createKeyPairSignerFromBytes, address, generateKeyPairSigner } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const Impl = process.env.WALLET === 'wasm' ? (await loadCore(), WasmWallet) : Wallet;
const BIN = os.homedir() + '/.local/share/solana/install/releases/4.4.2/solana-release/bin/solana';
const STAKE = address('Stake11111111111111111111111111111111111111');
const CLOCK = address('SysvarC1ock11111111111111111111111111111111');
const HISTORY = address('SysvarStakeHistory1111111111111111111111111');
const CONFIG = address('StakeConfig11111111111111111111111111111111');
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
let failed = 0;
const check = (name, ok, info = '') => { if (!ok) failed++; console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${info ? '  (' + info + ')' : ''}`); };

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'frccr-stake-'));
const keyFile = (name) => { const f = path.join(tmp, name + '.json'); execFileSync(BIN + '-keygen', ['new', '--no-bip39-passphrase', '--silent', '-o', f]); return f; };
const ownerFile = keyFile('owner');
const owner = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(ownerFile, 'utf8'))));
const cli = (...args) => execFileSync(BIN, [...args, '-u', RPC, '--keypair', ownerFile], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
const refused = (fn) => { try { fn(); return false; } catch { return true; } };
await rpc.requestAirdrop(owner.address, 20_000_000_000n).send();
while ((await rpc.getBalance(owner.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);

// 1. an FR-CCR account controlled only by a hash key
const P = { cluster: sha256(new TextEncoder().encode('solana-localnet')), a_log2: 4, m: 4, dcom: 6, drev: 90, d0: 1_000_000, g: 256, cap: 10 };
const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
const w = new Impl({ key, params: P, rpc: RPC, payer: owner, txVersion: 1 });
const rec = new Impl({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer: owner });
const vault = await w.vault();
const reg = await send(rpc, owner, [F.ixRegister(vault, owner, w.lbl, P, w.root(0, 0), rec.root(0, 0)),
  getTransferSolInstruction({ source: owner, destination: vault, amount: 1_000_000_000n })]);
if (!reg.ok) throw new Error('register: ' + reg.err);

// 2. two ordinary stake accounts made with the Ed25519 key, then both authorities handed to the FR-CCR account
const stakeA = address(execFileSync(BIN + '-keygen', ['pubkey', keyFile('a')], { encoding: 'utf8' }).trim());
const stakeB = address(execFileSync(BIN + '-keygen', ['pubkey', keyFile('b')], { encoding: 'utf8' }).trim());
cli('create-stake-account', path.join(tmp, 'a.json'), '2');
cli('create-stake-account', path.join(tmp, 'b.json'), '2');
for (const s of [stakeA, stakeB]) cli('stake-authorize', s, '--new-stake-authority', vault, '--new-withdraw-authority', vault);
const auth = (s) => cli('stake-account', s).split('\n').filter((l) => /Authority/.test(l)).map((l) => l.split(':')[1].trim());
check('both stake accounts now name the FR-CCR account as stake and withdraw authority', [stakeA, stakeB].every((s) => auth(s).every((a) => a === vault)));
check('the old Ed25519 key can no longer withdraw', refused(() => cli('withdraw-stake', stakeB, owner.address, '0.5')));

const meta = (a, isSigner, isWritable) => ({ address: a, pubkey: F.addrBytes(a), isSigner, isWritable });
const ix = (tag, extra = new Uint8Array()) => { const d = new Uint8Array(4 + extra.length); new DataView(d.buffer).setUint32(0, tag, true); d.set(extra, 4); return d; };
const invoke = (metas, data) => ({ type: 'invoke', program: F.addrBytes(STAKE), programAddress: STAKE, metas, data });
const run = async (kind) => { const r = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind }); return r; };

const deleg = async (s) => (await rpc.getAccountInfo(s, { encoding: 'jsonParsed', commitment: 'confirmed' }).send()).value.data.parsed.info.stake?.delegation;

// 3. delegate A to the local validator's vote account, by commit and reveal
const { current } = await rpc.getVoteAccounts().send();
const vote = address(current[0].votePubkey);
const d = await run(invoke([meta(stakeA, false, true), meta(vote, false, false), meta(CLOCK, false, false), meta(HISTORY, false, false), meta(CONFIG, false, false), meta(vault, true, false)], ix(2)));
check('FR-CCR delegates stake account A', d.done && (await deleg(stakeA))?.voter === vote, d.log.join('>'));

// 4. deactivate A
const x = await run(invoke([meta(stakeA, false, true), meta(CLOCK, false, false), meta(vault, true, false)], ix(5)));
const dA = await deleg(stakeA);
// deactivated in the epoch it was delegated, so it never activates: the account records the deactivation epoch
check('FR-CCR deactivates stake account A', x.done && dA && dA.deactivationEpoch !== '18446744073709551615', `delegated to ${dA?.voter?.slice(0, 8)}, deactivation epoch ${dA?.deactivationEpoch}`);

// 5. withdraw from B (never delegated) to a fresh address
const to = (await generateKeyPairSigner()).address;
const amt = new Uint8Array(8); new DataView(amt.buffer).setBigUint64(0, 1_000_000_000n, true);
const wd = await run(invoke([meta(stakeB, false, true), meta(to, false, true), meta(CLOCK, false, false), meta(HISTORY, false, false), meta(vault, true, false)], ix(4, amt)));
const got = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value;
check('FR-CCR withdraws 1 SOL from stake account B', wd.done && got === 1_000_000_000n, `${got} lamports`);

fs.rmSync(tmp, { recursive: true, force: true });
console.log(failed ? `${failed} FAILED` : 'all passed');
process.exit(failed ? 1 : 0);
