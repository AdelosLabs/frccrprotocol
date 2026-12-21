// Upgrade-authority demo: a program whose upgrade authority is an FR-CCR account. The only way to upgrade it is a
// hash-only commit and reveal; the deploy key that created it has no power left.
//   RPC=http://127.0.0.1:8999 node test/upgrade-demo.mjs      (local validator, CLI on PATH)
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { createSolanaRpc, createKeyPairSignerFromBytes, address, getProgramDerivedAddress, getAddressEncoder, AccountRole } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import * as F from '../frccr.mjs';
import { Wallet, send } from '../wallet.mjs';
import { loadCore, WasmWallet } from '../wasm-wallet.mjs';
import { getTransferSolInstruction } from './system.mjs';

const RPC = process.env.RPC || 'http://127.0.0.1:8999';
const rpc = createSolanaRpc(RPC);
const Impl = process.env.WALLET === 'wasm' ? (await loadCore(), WasmWallet) : Wallet;
const ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../..');
const BIN = os.homedir() + '/.local/share/solana/install/releases/4.4.2/solana-release/bin/solana';
const LOADER = address('BPFLoaderUpgradeab1e11111111111111111111111');
const RENT = address('SysvarRent111111111111111111111111111111111');
const CLOCK = address('SysvarC1ock11111111111111111111111111111111');
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const log = (...a) => console.log(...a);

// a throwaway deploy key for this demo (test-only, local validator)
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'frccr-demo-'));
const deployerFile = path.join(tmp, 'deployer.json');
execFileSync(os.homedir() + '/.local/share/solana/install/releases/4.4.2/solana-release/bin/solana-keygen', ['new', '--no-bip39-passphrase', '--silent', '-o', deployerFile]);
const deployer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(fs.readFileSync(deployerFile, 'utf8'))));
const cli = (...args) => execFileSync(BIN, [...args, '-u', RPC, '--keypair', deployerFile], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
await rpc.requestAirdrop(deployer.address, 20_000_000_000n).send();
while ((await rpc.getBalance(deployer.address, { commitment: 'confirmed' }).send()).value === 0n) await sleep(300);

// 1. an FR-CCR account controlled only by a hash key
const P = { cluster: sha256(new TextEncoder().encode('solana-localnet')), a_log2: 4, m: 4, dcom: 6, drev: 90, d0: 1_000_000, g: 256, cap: 10 };
const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
const w = new Impl({ key, params: P, rpc: RPC, payer: deployer, txVersion: 1 });
const rec = new Impl({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, payer: deployer });
const vault = await w.vault();
const reg = await send(rpc, deployer, [F.ixRegister(vault, deployer, w.lbl, P, w.root(0, 0), rec.root(0, 0)),
  getTransferSolInstruction({ source: deployer, destination: vault, amount: 1_000_000_000n })]);
if (!reg.ok) throw new Error('register: ' + reg.err);
log('FR-CCR account (PDA)', vault);

// 2. deploy v1 with the throwaway key, then hand the upgrade authority to the FR-CCR account
const programId = address(execFileSync(BIN.replace(/solana$/, 'solana-keygen'), ['pubkey', path.join(ROOT, 'keys/demo-keypair.json')], { encoding: 'utf8' }).trim());
cli('program', 'deploy', path.join(ROOT, 'target/demo/v1.so'), '--program-id', path.join(ROOT, 'keys/demo-keypair.json'));
cli('program', 'set-upgrade-authority', programId, '--new-upgrade-authority', vault, '--skip-new-upgrade-authority-signer-check');
const show = () => cli('program', 'show', programId);
log('demo program', programId, '\n' + show().split('\n').filter((l) => /Authority|Last Deployed/.test(l)).join('\n'));

async function callDemo() {
  const r = await send(rpc, deployer, [{ programAddress: programId, accounts: [], data: new Uint8Array() }]);
  const tx = await rpc.getTransaction(r.sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 1 }).send();
  return (tx?.meta?.logMessages || []).find((l) => l.includes('frccr-demo')) || r.err;
}
log('call before:', await callDemo());

// 3. stage v2 in a buffer whose authority is also the FR-CCR account
const bufOut = cli('program', 'write-buffer', path.join(ROOT, 'target/demo/v2.so'));
const buffer = address(bufOut.match(/Buffer: (\w+)/)[1]);
cli('program', 'set-buffer-authority', buffer, '--new-buffer-authority', vault);
log('v2 staged in buffer', buffer);

// 4. the old deploy key cannot upgrade any more
let direct;
try { cli('program', 'upgrade', buffer, programId); direct = 'UPGRADED (unexpected)'; }
catch (e) { direct = 'refused: ' + (String(e.stderr || e.message).match(/Error: [^\n]*/) || ['?'])[0]; }
log('direct upgrade with the old deploy key:', direct);

// 5. upgrade through FR-CCR: the committed action is the loader's Upgrade instruction, signed by the account's PDA
const [programData] = await getProgramDerivedAddress({ programAddress: LOADER, seeds: [getAddressEncoder().encode(programId)] });
const metas = [
  { address: programData, isSigner: false, isWritable: true },
  { address: programId, isSigner: false, isWritable: true },
  { address: buffer, isSigner: false, isWritable: true },
  { address: deployer.address, isSigner: false, isWritable: true }, // spill: receives the buffer's lamports
  { address: RENT, isSigner: false, isWritable: false },
  { address: CLOCK, isSigner: false, isWritable: false },
  { address: vault, isSigner: true, isWritable: false },            // upgrade authority: the FR-CCR PDA
];
const kind = { type: 'invoke', program: F.addrBytes(LOADER), programAddress: LOADER,
  metas: metas.map((m) => ({ ...m, pubkey: F.addrBytes(m.address) })), data: Uint8Array.of(3, 0, 0, 0) }; // Upgrade
const t0 = Date.now();
const r = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind });
log(`FR-CCR upgrade ${r.done ? 'final' : 'NOT DONE'} in ${((Date.now() - t0) / 1000).toFixed(1)} s`, r.log.join('>'), w.lastRevealErr || '');
log('call after:', await callDemo());
log(show().split('\n').filter((l) => /Authority|Last Deployed/.test(l)).join('\n'));
fs.rmSync(tmp, { recursive: true, force: true });
process.exit(r.done ? 0 : 1);
