// Types for enroll.mjs: the optional directory from an ordinary wallet address to its FR-CCR account.
import type { Address, Instruction, TransactionSigner } from '@solana/kit';

export const ENROLL: Address;
export const CLOCK: Address;
export const ENTRY_LEN: 112;
export function entryAddress(owner: Address): Promise<Address>;
export function ixEnroll(owner: TransactionSigner, payer: TransactionSigner, vault: Address, lbl: Uint8Array, lamports: number | bigint, opts?: { sign?: boolean }): Promise<Instruction>;
export function decodeEntry(b: Uint8Array): { owner: Address; label: Uint8Array; vault: Address; slot: bigint } | null;
