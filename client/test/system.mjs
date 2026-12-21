// Minimal System Program transfer instruction (to fund vaults in tests) without another dependency.
import { AccountRole, address } from '@solana/kit';
const SYSTEM = address('11111111111111111111111111111111');
export function getTransferSolInstruction({ source, destination, amount }) {
  const data = new Uint8Array(12);
  const dv = new DataView(data.buffer);
  dv.setUint32(0, 2, true);
  dv.setBigUint64(4, BigInt(amount), true);
  return { programAddress: SYSTEM, accounts: [{ address: source.address, role: AccountRole.WRITABLE_SIGNER, signer: source }, { address: destination, role: AccountRole.WRITABLE }], data };
}
