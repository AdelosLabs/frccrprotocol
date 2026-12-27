// Types for wasm-wallet.mjs: the same wallet with its decisions made by the Rust core compiled to WebAssembly.
import type { Bytes, Kind } from './frccr.js';
import { Wallet, WalletOptions } from './wallet.js';

export interface Core {
  label(key: Bytes): Bytes;
  falconKey(key: Bytes, lbl: Bytes, epoch: number, n: number): { sk: Bytes; pk: Bytes };
  /** Sign with fresh randomness `rnd` (32 bytes). */
  falconSign(sk: Bytes, rnd: Bytes, msg: Bytes): Bytes;
  falconPrepare(pk: Bytes): Bytes;
  falconKeyHash(pk: Bytes): Bytes;
  falconMsg(program: Bytes, lbl: Bytes, epoch: number, seq: number | bigint, to: Bytes, lamports: number | bigint): Bytes;
}
/** Load the WebAssembly core once: module bytes, a URL, or nothing (Node reads the bundled file). */
export function loadCore(src?: Uint8Array | ArrayBuffer | string): Promise<Core>;
export function kindBytes(kind: Kind): Bytes;
/** Call loadCore() first. */
export class WasmWallet extends Wallet {
  constructor(o: WalletOptions);
}
