// Stake-weighted finality witnesses on devnet (docs/QUANTUM-STRICT.md), against the deployed program.
//   FRCCR_RPC=<devnet URL> PAYER=~/.config/solana/id.json node test/devnet-witness.mjs
// On devnet, Alpenglow roots follow finality closely, so an honest reveal lands before the program's 32-slot
// fallback and the witnesses are really checked. Each case chooses the witness list by hand.
import { createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, getAddressDecoder } from '@solana/kit';
import { getTransferSolInstruction } from './system.mjs';
import { sha256 } from '@noble/hashes/sha2';
import { randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import * as F from '../frccr.mjs';
import { Wallet, send, errCode, E, AFTERGLOW, STAKES } from '../wallet.mjs';

const RPC = process.env.FRCCR_RPC;
if (!RPC) throw new Error('set FRCCR_RPC');
const rpc = createSolanaRpc(RPC);
const mask = (s) => String(s).replace(/api-key=[^&" ]*/g, 'api-key=***');
const P = { cluster: sha256(new TextEncoder().encode('solana-devnet')), a_log2: 2, m: 2, dcom: 8, drev: 150, d0: 10_000, g: 64, cap: 3 };
const results = [];
const check = (name, ok, detail = '') => { results.push(ok); console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? '  (' + mask(detail) + ')' : ''}`); };
const code = (e) => errCode({ err: e }) ?? (/custom program error: 0x([0-9a-f]+)/i.exec(e) ? parseInt(/custom program error: 0x([0-9a-f]+)/i.exec(e)[1], 16) : 'other');

async function table() {
  const { value } = await rpc.getAccountInfo(STAKES.current, { encoding: 'base64', commitment: 'confirmed' }).send();
  const d = Buffer.from(value.data[0], 'base64'), n = d.readUInt16LE(16), ad = getAddressDecoder();
  const rows = Array.from({ length: n }, (_, k) => ({ vote: ad.decode(d.subarray(24 + 8 * n + 32 * k, 24 + 8 * n + 32 * k + 32)), stake: d.readBigUInt64LE(24 + 8 * k) }));
  return { epoch: d.readBigUInt64LE(0), total: d.readBigUInt64LE(8), rows };
}

async function transfer(w, vault, witnesses) {
  if (witnesses) w.voteWitnesses = async () => witnesses; else { delete w.voteWitnesses; w._votes = null; }
  w.revealErrs = [];
  const to = (await generateKeyPairSigner()).address;
  const r = await w.run({ requestId: new Uint8Array(randomBytes(16)), kind: { type: 'transfer', to: F.addrBytes(to), toAddress: to, lamports: 1_000_000n } }, { timeoutMs: 180_000 });
  const v = F.decodeVault(Buffer.from((await rpc.getAccountInfo(vault, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64'));
  // the reveal is the newest successful transaction on the vault; its attempt closed dcom slots after the window opened
  const sigs = await rpc.getSignaturesForAddress(vault, { limit: 20, commitment: 'confirmed' }).send();
  const ok = sigs.filter((x) => !x.err);
  const landed = ok.length ? BigInt(ok[0].slot) : null;
  const commits = ok.slice(1).map((x) => BigInt(x.slot));
  const opened = commits.length ? commits[0] : null;
  const got = (await rpc.getBalance(to, { commitment: 'confirmed' }).send()).value;
  return { done: r.done && got === 1_000_000n, landed, opened, codes: [...new Set(w.revealErrs.map(code))], main: v.main.i, log: r.log.join('>') };
}

async function main() {
  const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(readFileSync(process.env.PAYER, 'utf8'))));
  const t = await table();
  const { epoch } = await rpc.getEpochInfo().send();
  console.log(`stakes table epoch ${t.epoch} (clock ${epoch}), ${t.rows.length} validators`);

  const key = new Uint8Array(randomBytes(64)), recKey = new Uint8Array(randomBytes(64));
  const w = new Wallet({ key, params: P, rpc: RPC, finalRpcs: [RPC], payer, pqWitnesses: true });
  const rec = new Wallet({ key: recKey, labelKey: key, track: F.TRACK_RECOVERY, params: P, rpc: RPC, finalRpcs: [RPC], payer });
  const vault = await w.vault();
  const r0 = await send(rpc, payer, [F.ixRegister(vault, payer, w.lbl, P, w.root(0, 0), rec.root(0, 0)),
    getTransferSolInstruction({ source: payer, destination: vault, amount: 30_000_000n })], { version: 0 });
  if (!r0.ok) throw new Error('register failed: ' + mask(r0.err));
  console.log('account', vault);

  // A: the wallet's own choice (checkpoint, table, largest vote accounts up to half the stake)
  const chosen = await w.voteWitnesses();
  const a = await transfer(w, vault, null);
  check('D1 the wallet\'s witnesses (table and largest validators) are accepted at once', a.done && a.codes.length === 0,
    `${chosen.length} witnesses; landed ${a.landed}, commit ${a.opened}, errors ${a.codes}; ${a.log}`);

  // B: the table and the smallest listed validator only: far under a third of stake
  const small = t.rows[t.rows.length - 1];
  const b = await transfer(w, vault, [STAKES.current, small.vote]);
  const share = Number((small.stake * 10_000n) / t.total) / 100;
  check('D2 with the table, a validator holding under a third of stake is not enough: refused until the fallback',
    b.done && b.codes.includes(E.FinalityNotProven), `${share}% of stake; landed ${b.landed}, commit ${b.opened}, errors ${b.codes}`);

  // C: the same validator without the table counts as before (any vote account at or past the close)
  const c = await transfer(w, vault, [small.vote]);
  check('D3 without the table the same validator is accepted as before', c.done && c.codes.length === 0, `landed ${c.landed}, commit ${c.opened}, errors ${c.codes}`);

  // D: Afterglow's checkpoint alone, while it is still empty on devnet: proves nothing, the fallback applies
  const d = await transfer(w, vault, [AFTERGLOW.latest]);
  check('D4 an empty Afterglow checkpoint proves nothing: refused until the fallback', d.done && d.codes.includes(E.FinalityNotProven),
    `landed ${d.landed}, commit ${d.opened}, errors ${d.codes}`);

  const pass = results.filter(Boolean).length;
  console.log(`\n${pass}/${results.length} passed`);
  process.exit(pass === results.length ? 0 : 1);
}
main().catch((e) => { console.error(mask(e?.stack || e)); process.exit(1); });
