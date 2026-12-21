// Vectors for crates/frccr-engine (tests/wire.rs), from @solana/kit and this client's builders: an independent
// implementation of the same formats. Deterministic: the same seed writes the same file.
//   node test/engine-vectors.mjs > ../crates/frccr-engine/tests/vectors/wire.json
import { compileTransactionMessage, createTransactionMessage, setTransactionMessageFeePayer, appendTransactionMessageInstructions,
  setTransactionMessageLifetimeUsingBlockhash, getCompiledTransactionMessageEncoder, pipe, AccountRole, address, getAddressDecoder,
  createKeyPairSignerFromPrivateKeyBytes, setTransactionMessageConfig } from '@solana/kit';
import { sha256 } from '@noble/hashes/sha2';
import * as F from '../frccr.mjs';

let x = 0x5eed; const rnd = () => { x = (x * 1103515245 + 12345) >>> 0; return x / 4294967296; };
const bytes = (n) => Uint8Array.from({ length: n }, () => Math.floor(rnd() * 256));
const hex = (b) => Buffer.from(b).toString('hex');
const ad = getAddressDecoder();
const addr = (b) => ad.decode(b);
const enc = getCompiledTransactionMessageEncoder();
const ROLES = [AccountRole.READONLY, AccountRole.WRITABLE, AccountRole.READONLY_SIGNER, AccountRole.WRITABLE_SIGNER];

function compile(payer, ixs, bh, version = 'legacy', config = null) {
  const m = pipe(createTransactionMessage({ version }), (m) => (config ? setTransactionMessageConfig(config, m) : m), (m) => setTransactionMessageFeePayer(payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: addr(bh), lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstructions(ixs, m));
  return hex(enc.encode(compileTransactionMessage(m)));
}
const toJson = (ix) => ({ program: hex(F.addrBytes(ix.programAddress)), data: hex(ix.data),
  accounts: ix.accounts.map((a) => ({ key: hex(F.addrBytes(a.address)), role: a.role })) });

const out = { generic: [], frccr: [], pda: [], v1: [] };

// random instruction sets: shared accounts across instructions, every role, programs never written to
for (let n = 0; n < 400; n++) {
  const payerB = bytes(32), bh = bytes(32);
  const pool = Array.from({ length: 1 + Math.floor(rnd() * 8) }, () => bytes(32));
  if (rnd() < 0.3) pool.push(payerB); // the payer also named inside an instruction
  const progs = Array.from({ length: 1 + Math.floor(rnd() * 3) }, () => bytes(32));
  const ixs = Array.from({ length: 1 + Math.floor(rnd() * 4) }, () => ({
    programAddress: addr(progs[Math.floor(rnd() * progs.length)]),
    accounts: Array.from({ length: Math.floor(rnd() * 6) }, () => ({ address: addr(pool[Math.floor(rnd() * pool.length)]), role: ROLES[Math.floor(rnd() * 4)] })),
    data: bytes(Math.floor(rnd() * 40)),
  }));
  out.generic.push({ payer: hex(payerB), blockhash: hex(bh), ixs: ixs.map(toJson), kit: compile(addr(payerB), ixs, bh) });
}

// FR-CCR's own instructions, built by this client
const payer = await createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(7));
const P = { cluster: sha256(new TextEncoder().encode('solana-localnet')), a_log2: 3, m: 2, dcom: 6, drev: 90, d0: 1_000_000, g: 1, cap: 3 };
for (let n = 0; n < 40; n++) {
  const lbl = bytes(32), vault = await F.vaultAddress(lbl), bh = bytes(32);
  const d = bytes(48), s = bytes(48), hd = bytes(48), path = Array.from({ length: 3 }, () => bytes(48)), tau = bytes(100 + Math.floor(rnd() * 200));
  const to = bytes(32), prog = bytes(32), meta = bytes(32), votes = Array.from({ length: n % 4 }, () => bytes(32));
  const i = BigInt(Math.floor(rnd() * 1e9)), j = Math.floor(rnd() * 8), track = n % 2;
  const remaining = [{ address: addr(to), role: AccountRole.WRITABLE }, { address: addr(prog), role: AccountRole.READONLY },
    { address: addr(meta), role: AccountRole.WRITABLE }, { address: F.INSTRUCTIONS_SYSVAR, role: AccountRole.READONLY }];
  const sets = {
    register: [F.ixRegister(vault, payer, lbl, P, d, s)],
    commit_sealed: [F.ixCommit(vault, payer, track, i, j, d), F.ixCommit(vault, payer, track, i, j, s)],
    reveal: [F.ixReveal(vault, track, i, j, s, hd, path, tau, remaining, votes.map(addr))],
    reveal_pipelined: [F.ixReveal(vault, track, i, j, s, hd, path, tau, remaining.slice(0, 1), votes.map(addr)), F.ixCommit(vault, payer, track, i + 1n, 0, d)],
    migrate: [F.ixMigrate(vault, payer)],
  };
  for (const [name, ixs] of Object.entries(sets)) {
    out.frccr.push({ name, label: hex(lbl), vault: hex(F.addrBytes(vault)), blockhash: hex(bh), payer: hex(F.addrBytes(payer.address)),
      args: { track, i: String(i), j, d: hex(d), s: hex(s), hd: hex(hd), path: path.map(hex), tau: hex(tau), to: hex(to), prog: hex(prog), meta: hex(meta), votes: votes.map(hex),
        params: { cluster: hex(P.cluster), a_log2: P.a_log2, m: P.m, dcom: P.dcom, drev: P.drev, d0: P.d0, g: P.g, cap: P.cap } },
      ixs: ixs.map(toJson), kit: compile(payer.address, ixs, bh) });
  }
}
for (let n = 0; n < 200; n++) { const lbl = bytes(32); out.pda.push({ label: hex(lbl), vault: hex(F.addrBytes(await F.vaultAddress(lbl))) }); }
// version 1 (SIMD-0385): random instruction sets under random budgets, and the Falcon session transfer
for (let n = 0; n < 200; n++) {
  const payerB = bytes(32), bh = bytes(32);
  const pool = Array.from({ length: 1 + Math.floor(rnd() * 8) }, () => bytes(32));
  const progs = Array.from({ length: 1 + Math.floor(rnd() * 3) }, () => bytes(32));
  const ixs = Array.from({ length: 1 + Math.floor(rnd() * 4) }, () => ({
    programAddress: addr(progs[Math.floor(rnd() * progs.length)]),
    accounts: Array.from({ length: Math.floor(rnd() * 6) }, () => ({ address: addr(pool[Math.floor(rnd() * pool.length)]), role: ROLES[Math.floor(rnd() * 4)] })),
    data: bytes(Math.floor(rnd() * (n % 10 === 0 ? 1800 : 60))),
  }));
  const config = {};
  if (rnd() < 0.5) config.priorityFeeLamports = BigInt(Math.floor(rnd() * 1e9));
  if (rnd() < 0.5) config.computeUnitLimit = Math.floor(rnd() * 1_400_000);
  if (rnd() < 0.5) config.loadedAccountsDataSizeLimit = Math.floor(rnd() * 1_000_000);
  if (rnd() < 0.3) config.heapSize = 32 * 1024 * (1 + Math.floor(rnd() * 8));
  out.v1.push({ payer: hex(payerB), blockhash: hex(bh), ixs: ixs.map(toJson),
    budget: { fee: config.priorityFeeLamports === undefined ? null : String(config.priorityFeeLamports), cu: config.computeUnitLimit ?? null,
              loaded: config.loadedAccountsDataSizeLimit ?? null, heap: config.heapSize ?? null },
    kit: compile(addr(payerB), ixs, bh, 1, config) });
}
{
  const lbl = bytes(32), vault = await F.vaultAddress(lbl), to = bytes(32), bh = bytes(32), pk = bytes(897), sig = bytes(666);
  const ixs = [F.ixSessionTransferFalcon(vault, addr(to), 1_234_567n, 42n, pk, sig)];
  out.falcon = { vault: hex(F.addrBytes(vault)), to: hex(to), blockhash: hex(bh), payer: hex(F.addrBytes(payer.address)), lamports: '1234567', seq: '42',
    pk: hex(pk), sig: hex(sig), ixs: ixs.map(toJson), kit: compile(payer.address, ixs, bh, 1, { computeUnitLimit: 1_400_000, loadedAccountsDataSizeLimit: 1_000_000 }) };
}
console.log(JSON.stringify(out));
