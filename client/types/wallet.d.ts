// Types for wallet.mjs: the stateless wallet. A device holds only its key; every decision is recomputed from the chain.
import type { Address, Instruction, TransactionSigner } from '@solana/kit';
import type { Bytes, Kind, Params, Track } from './frccr.js';

export { address } from '@solana/kit';

export interface SendResult { ok: boolean; err?: string; sig?: string }
export interface SendOptions { fee?: number; version?: 'auto' | 0 | 1 | 2; [k: string]: unknown }
/** The most a legacy or v0 transaction may hold on the wire, in bytes. */
export const LEGACY_MAX: 1232;
/** Send instructions in one transaction paid by `payer`. Never throws: failures come back as { ok: false, err }. */
export function send(rpc: unknown, payer: TransactionSigner, ixs: Instruction[], opts?: SendOptions): Promise<SendResult>;
/** The program's custom error code in a failed result, or null. */
export function errCode(r: SendResult): number | null;
/** The program's error codes by name. */
export const E: Readonly<Record<string, number>>;

export interface Request {
  /** 16 bytes, unique per request: the program executes a request at most once. */
  requestId: Bytes;
  kind: Kind;
}
export type StepState = 'done' | 'waiting' | 'withheld' | (string & {});

export interface WalletOptions {
  /** This device's key: 64 bytes (main key, or the recovery key for a recovery device). */
  key: Bytes;
  /** The main key the account's label comes from; defaults to `key`. */
  labelKey?: Bytes;
  /** The label itself, for an account whose keys were rotated. */
  lbl?: Bytes;
  track?: Track;
  /** The account's registered parameters. */
  params: Params;
  /** Provider for the latest view and for sending. */
  rpc: string;
  /** Optional websocket for confirmations. */
  ws?: string;
  /** Providers that must all agree on the finalized view before a credential is released (Rule D). */
  finalRpcs?: string[];
  /** Extra providers every commit and reveal is also broadcast through. */
  sendRpcs?: string[];
  /** Pays fees and deposits. A relayer: holds no authority over the account. */
  payer: TransactionSigner;
  /** Transaction version for reveals. 'auto' (default): the ordinary v0 format when the reveal fits 1,232 bytes, which
   * every reader decodes, and the 4,096-byte v1 format only when it does not. */
  txVersion?: 'auto' | 0 | 1 | 2;
  /** Starting priority fee, micro-lamports per compute unit. */
  fee?: number;
  /** When this wallet opens a window, fill it in the same transaction. */
  seal?: boolean;
  /** Called when an attempt ends while the request is pending: someone else's commitments, censorship, or a failed reveal. */
  onBurn?: (e: { burns: number; i: bigint; j: number; fee: number }) => void;
  /** Test hook: receives the reveal instruction; return false to withhold it. */
  onReveal?: (ix: Instruction) => boolean | void;
}

export class Wallet {
  constructor(o: WalletOptions);
  readonly lbl: Bytes;
  params: Params;
  /** Per-run latency breakdown: each state and when it was first seen. */
  timeline?: { s: StepState; ms: number }[];
  lastError?: string;
  /** The last reveal that could not be sent, and why. */
  lastRevealErr?: string;
  vault(): Promise<Address>;
  root(epoch: number, i: number | bigint): Uint8Array;
  /** One decision from fresh views: commit, wait, reveal, or done. Safe to call again after any error. */
  step(req: Request, next?: Request): Promise<StepState>;
  /** Repeat `step` until the request is final or time runs out. */
  run(req: Request, opts?: { timeoutMs?: number; pollMs?: number; next?: Request }): Promise<{ done: boolean; log: StepState[] }>;
  /** Run several requests pipelined: each reveal carries the next commitment. */
  runQueue(reqs: Request[], opts?: { timeoutMs?: number; pollMs?: number }): Promise<{ done: boolean; log: StepState[] }[]>;
  veto(opts?: Record<string, unknown>): Promise<SendResult>;
  claim(): Promise<SendResult | { ok: false; [k: string]: unknown }>;
}
