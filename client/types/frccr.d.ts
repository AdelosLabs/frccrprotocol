// Types for frccr.mjs: every FR-CCR encoding, the instruction builders and the account decoders.
// Byte strings are Uint8Array; 64-bit counters read from the chain are bigint.
import type { Address, Instruction, AccountMeta } from '@solana/kit';

export type Bytes = Uint8Array;
/** A 48-byte (384-bit) Keccak digest: every root, head, leaf and commitment. */
export type Digest = Uint8Array;

export const N: 48;
export const TAGS: Readonly<Record<'secret' | 'head' | 'leaf' | 'node' | 'commit' | 'ctx' | 'action' | 'label' | 'params' | 'bnode' | 'spine', Bytes>>;
export const SHAPE_BANDED: 0x80;
export const SHAPE_RESERVED: 0x60;
export const MAX_HEIGHT: 20;
export const TRACK_MAIN: 0;
export const TRACK_RECOVERY: 1;
export type Track = number;

/** An account's parameters, fixed at registration and bound into every context through paramsHash. */
export interface Params {
  /** 32-byte cluster tag (genesis hash on devnet and mainnet). */
  cluster: Bytes;
  /** Tree height in the low 7 bits; SHAPE_BANDED (0x80) for the banded tree. */
  a_log2: number;
  m: number;
  /** Commit window, in slots. */
  dcom: number;
  /** Reveal window, in slots. */
  drev: number;
  /** Base deposit in lamports; doubles every `g` attempts, at most `cap` times. */
  d0: number | bigint;
  g: number;
  cap: number;
}

export function height(p: Params): number;
export function banded(p: Params): boolean;
export function attempts(p: Params): number;
export function enterRecovery(j: number, p: Params): number;
export function bareSpare(j: number, p: Params): boolean;

export function cat(...xs: Bytes[]): Bytes;
export function hex(b: Bytes): string;
export function eq(a: Bytes, b: Bytes): boolean;
/** The tagged 384-bit hash: H(tag, parts...). */
export function H(t: Bytes, ...parts: Bytes[]): Digest;
export function encodeParams(p: Params): Bytes;
export function paramsHash(p: Params): Digest;
/** The deposit attempt `j` posts, in lamports. */
export function deposit(p: Params, j: number): bigint;
/** The account's 32-byte label, from its main key. The vault address comes from the label only. */
export function label(key: Bytes): Bytes;
/** The main and recovery keys (64 bytes each) a seed derives. */
export function seedKeys(seed: Bytes): [Bytes, Bytes];

/** Everything one attempt is bound to. */
export interface Ctx {
  paramsHash: Digest;
  cluster: Bytes;
  program: Bytes;
  label: Bytes;
  epoch: number;
  track: Track;
  i: number | bigint;
  j: number;
}
export function encodeCtx(c: Ctx): Bytes;
/** The one-time credential for attempt c. Never leaves the device before the reveal. */
export function secret(key: Bytes, c: Ctx): Digest;
export function head(c: Ctx, s: Digest): Digest;
export function leaf(c: Ctx, hd: Digest): Digest;
export function node(cell: Bytes, level: number, index: number, l: Digest, r: Digest): Digest;

/** A flat tree as its levels, leaves first. */
export function buildTree(key: Bytes, base: Ctx, aLog2: number): Digest[][];
export function pathOf(levels: Digest[][], j: number): Digest[];
export function rootOf(levels: Digest[][]): Digest;
export function slot(j: number, n: number): { b: number; k: number } | { tail: true } | null;
export function bandedPathLen(j: number, n: number): number | null;
export interface BandedTree { n: number; bands: Digest[][][]; spine: Digest[] }
export function buildBanded(key: Bytes, base: Ctx, n: number): BandedTree;
export function bandedPath(t: BandedTree, j: number): Digest[];
export function bandedRootFromPath(ctx: Ctx, hd: Digest, path: Digest[], n: number): Digest | null;
/** A cell's tree in the account's shape (flat or banded). */
export function cellTree(key: Bytes, base: Ctx, params: Params): { root: Digest; path(j: number): Digest[] };

export interface AccountMetaLike { pubkey: Bytes; isSigner: boolean; isWritable: boolean }
export interface Expect { account: Bytes; what: number; min: number | bigint; max: number | bigint; address?: Address }
/** What an action does. Everything its effect depends on is inside the encoding (binding completeness). */
export type Kind =
  | { type: 'transfer'; to: Bytes; lamports: number | bigint; /** Optional: derived from `to`. */ toAddress?: Address }
  | { type: 'invoke'; program: Bytes; metas: (AccountMetaLike & { address?: Address })[]; data: Bytes; programAddress?: Address }
  | { type: 'rotate'; mainRoot: Digest; recRoot: Digest }
  | { type: 'noop' }
  | { type: 'batch'; items: Kind[] }
  | { type: 'tip'; lamports: number | bigint }
  | { type: 'session_grant'; key: Bytes; expiresSlot: number | bigint; cap: number | bigint }
  | { type: 'session_revoke' }
  | { type: 'session_grant_falcon'; pkHash: Bytes; expiresSlot: number | bigint; cap: number | bigint }
  | { type: 'session_grant_wots'; root: Bytes; expiresSlot: number | bigint; cap: number | bigint }
  | { type: 'solo'; inner: Kind }
  | { type: 'bound'; expect: Expect[]; inner: Kind }
  | { type: 'set_policy'; cap?: number | bigint; window?: number | bigint; hold?: number | bigint; d0?: number | bigint; allow?: Bytes[]; off?: boolean }
  | { type: 'set_guardians'; tips: [Bytes, Bytes]; deposit: number | bigint }
  | { type: 'set_duress'; tip: Bytes }
  | { type: 'set_heir'; to: Bytes; tip: Bytes; wait: number | bigint }
  | { type: 'add_device'; d: number; root: Digest }
  | { type: 'revoke_device'; d: number }
  | { type: 'veto' };
export function encodeKind(k: Kind): Bytes;
export interface Action {
  cluster: Bytes; program: Bytes; label: Bytes; epoch: number; track: Track; i: number | bigint;
  /** 16 bytes; a request executes at most once. */
  requestId: Bytes;
  nextRoot: Digest;
  kind: Kind;
}
export function encodeAction(a: Action): Bytes;
export function commitment(c: Ctx, actionBytes: Bytes, s: Digest): Digest;

export const PROGRAM: Address;
export const SYSTEM: Address;
export const INSTRUCTIONS_SYSVAR: Address;
export function addrBytes(a: Address): Bytes;
export function vaultAddress(lbl: Bytes): Promise<Address>;

type Ix = Instruction & { accounts: AccountMeta[]; data: Bytes };
type Signer = { address: Address };
export function ixRegister(vault: Address, payer: Signer, lbl: Bytes, p: Params, mainRoot: Digest, recRoot: Digest): Ix;
export function ixCommit(vault: Address, payer: Signer, track: Track, i: number | bigint, j: number, digest: Digest): Ix;
export function ixReveal(vault: Address, track: Track, i: number | bigint, j: number, s: Digest, hd: Digest, path: Digest[], actionBytes: Bytes, remaining?: AccountMeta[], votes?: Address[]): Ix;
export function ixSessionTransfer(vault: Address, session: Signer, to: Address, lamports: number | bigint): Ix;
export function ixSessionTransferFalcon(vault: Address, to: Address, lamports: number | bigint, seq: number | bigint, prepared: Bytes, sig: Bytes): Ix;
export function ixSessionTransferWots(vault: Address, to: Address, lamports: number | bigint, seq: number | bigint, sig: Bytes, path: Bytes[]): Ix;
export function ixMigrate(vault: Address, payer: Signer): Ix;
export function ixPoke(vault: Address): Ix;
export function ixExecuteHeld(vault: Address, actionBytes: Bytes, remaining?: AccountMeta[]): Ix;
export function ixVeto(vault: Address, track: Track, i: number | bigint, j: number, s: Digest, hd: Digest, path: Digest[]): Ix;
export function ixRecoveryClaim(vault: Address, i: number | bigint, j: number, s: Digest, hd: Digest, path: Digest[]): Ix;
export function ixRecoveryFinish(vault: Address): Ix;
export function ixVetoChain(vault: Address, payer: Signer, who: number, x: Bytes): Ix;
export function ixHeirClaim(vault: Address, x: Bytes): Ix;
export function ixHeirFinish(vault: Address, heir: Address): Ix;

export const GUARD: Readonly<{ LEN: 765; DEVICES: 4; TRACK_DEVICE0: 2; CHAIN_LEN: 1024; WOTS_HEIGHT: 10; MAX_SLOTS: 6048000 }>;
export function chainStep(x: Bytes): Digest;
export function chainTip(seed: Bytes): Digest;
export function chainCredential(seed: Bytes, used: number): Digest;
export function wotsSeed(key: Bytes, lbl: Bytes, epoch: number, track: Track, cell: number | bigint): Bytes;
export function wotsMsg(program: Bytes, lbl: Bytes, epoch: number, seq: number | bigint, to: Bytes, lam: number | bigint): Bytes;
export function wotsLeaf(seed: Bytes, lbl: Bytes, epoch: number, leaf: number): Bytes;
export function wotsTree(seed: Bytes, lbl: Bytes, epoch: number): Bytes[][];
export function wotsRoot(levels: Bytes[][]): Bytes;
export function wotsPath(levels: Bytes[][], leaf: number): Bytes[];
export function wotsSign(seed: Bytes, lbl: Bytes, epoch: number, leaf: number, m: Bytes): Bytes;

/** u64::MAX: "no window open". */
export const NONE: bigint;
export const VAULT_SPACE: number;

export interface TrackState { i: bigint; j: number; root: Digest }
export interface Chain { tip: Digest; uses: number }
export interface Guard {
  active: boolean; locked: boolean; openTrack: number;
  cap: bigint; window: bigint; hold: bigint; winStart: bigint; winSpent: bigint; d0: bigint;
  allow: Bytes[];
  held: { digest: Digest; mature: bigint; epoch: number } | null;
  guardians: [Chain | null, Chain | null];
  guardDeposit: bigint;
  duress: Chain | null;
  heir: ({ to: Bytes; wait: bigint; claimAt: bigint } & Chain) | null;
  devices: { active: boolean; i: bigint; j: number; root: Digest }[];
  wotsBase: bigint; wotsTrack: number; wotsCell: bigint;
}
export function decodeGuard(b: Bytes): Guard | null;
export function heldDigest(actionBytes: Bytes): Digest;

export interface Vault {
  label: Bytes; bump: number;
  params: Params & { d0: bigint };
  epoch: number;
  /** 0 normal, 1 recovery, 2 frozen. */
  mode: number;
  main: TrackState; rec: TrackState;
  openAt: bigint;
  /** Commitments in the open window. */
  c: Digest[];
  recent: Bytes[];
  session: { key: Bytes; expiresSlot: bigint; cap: bigint; spent: bigint; scheme?: number; seq?: bigint } | null;
  claimAt: bigint;
  guard: Guard | null;
}
export function decodeVault(b: Bytes): Vault;
export function trackOf(v: Vault, t: Track): TrackState | Guard['devices'][number] | null;
export type Phase = 'idle' | 'open' | 'reveal' | 'dead';
/** The account as the program would see it at `slot`, with a due window death applied. */
export function project(v: Vault, slot: number | bigint, track?: Track): Vault & {
  phase: Phase; track: Track; cur: TrackState | null; usable: boolean; openTrack: Track | null;
};
