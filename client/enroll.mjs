// FR-CCR enrollment registry client (programs/enroll): bind an Ed25519 address to an FR-CCR account, signed by that
// address, write-once. See programs/enroll/src/lib.rs for the layout.
import { address, getProgramDerivedAddress, getAddressEncoder, getAddressDecoder, AccountRole } from '@solana/kit';
import * as F from './frccr.mjs';

export const ENROLL = address(process.env.FRCCR_ENROLL_PROGRAM || '7NhXhuVfq7ooSXV5MEauByyuex32NLQesgNixv6gV9TV');
export const CLOCK = address('SysvarC1ock11111111111111111111111111111111');
export const ENTRY_LEN = 112;
const ae = getAddressEncoder(), ad = getAddressDecoder();

export async function entryAddress(owner) {
  const [pda] = await getProgramDerivedAddress({ programAddress: ENROLL, seeds: [new TextEncoder().encode('enroll'), ae.encode(owner)] });
  return pda;
}

/** `owner` is a signer (the Ed25519 wallet); pass `{ sign: false }` only to test that the program refuses it. */
export async function ixEnroll(owner, payer, vault, lbl, lamports, { sign = true } = {}) {
  const data = new Uint8Array(41);
  data[0] = 0; data.set(lbl, 1); new DataView(data.buffer).setBigUint64(33, BigInt(lamports), true);
  return {
    programAddress: ENROLL,
    accounts: [
      sign ? { address: owner.address, role: AccountRole.READONLY_SIGNER, signer: owner } : { address: owner.address, role: AccountRole.READONLY },
      { address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer },
      { address: await entryAddress(owner.address), role: AccountRole.WRITABLE },
      { address: vault, role: AccountRole.READONLY },
      { address: CLOCK, role: AccountRole.READONLY },
      { address: F.SYSTEM, role: AccountRole.READONLY },
    ],
    data,
  };
}

export function decodeEntry(b) {
  if (b.length !== ENTRY_LEN || new TextDecoder().decode(b.subarray(0, 8)) !== 'FRCCRENR') return null;
  return { owner: ad.decode(b.subarray(8, 40)), label: b.slice(40, 72), vault: ad.decode(b.subarray(72, 104)),
           slot: new DataView(b.buffer, b.byteOffset + 104, 8).getBigUint64(0, true) };
}
