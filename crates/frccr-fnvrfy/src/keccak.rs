//! Keccak-f[1600] and SHAKE256 (FIPS 202), absorbing and squeezing whole 64-bit lanes.
//!
//! The Solana VM charges one unit per instruction and has no rotate. The permutation is written out with constant
//! indices so no work goes to index arithmetic, and the sponge moves eight bytes per lane operation instead of one.

/// FIPS 202 section 3.2.5: the round constants of iota.
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// FIPS 202 section 3.2.2: the rotation of lane (x, y), indexed x + 5y.
const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// Keccak-f[1600]: 24 rounds of theta, rho and pi, chi, iota over the 25 lanes, indexed x + 5y.
///
/// Rounds alternate between the state and a second buffer, two per pass. `round` (written out by
/// tools/gen-keccak.py) builds each output row from its five source lanes at once, so only one row is live: on a VM
/// with ten registers that keeps lanes out of the stack. The lanes in MASK are held complemented during the rounds,
/// which lets chi go without most of its NOTs (the VM has no and-not). tests/keccak.rs checks it against the loop form.
pub fn permute(s: &mut [u64; 25]) {
    for i in MASK { s[i] = !s[i]; }
    let mut e = [0u64; 25];
    for rc in RC.chunks_exact(2) {
        round(s, &mut e, rc[0]);
        round(&e, s, rc[1]);
    }
    for i in MASK { s[i] = !s[i]; }
}

// not inlined: LLVM would lift both states into 50 values and spill them; through pointers each lane is
// loaded when it is used
#[inline(never)]
#[rustfmt::skip]
fn round(a: &[u64; 25], e: &mut [u64; 25], rc: u64) {
    // theta's column parities and the value each column takes
    let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];
    let d0 = c4 ^ c1.rotate_left(1);
    let d1 = c0 ^ c2.rotate_left(1);
    let d2 = c1 ^ c3.rotate_left(1);
    let d3 = c2 ^ c4.rotate_left(1);
    let d4 = c3 ^ c0.rotate_left(1);
    let a = core::hint::black_box(a);
    // output row 0: theta, rho and pi into b, then chi and iota
    let b0 = a[0] ^ d0;
    let b1 = (a[6] ^ d1).rotate_left(44);
    let b2 = (a[12] ^ d2).rotate_left(43);
    let b3 = (a[18] ^ d3).rotate_left(21);
    let b4 = (a[24] ^ d4).rotate_left(14);
    e[0] = b0 ^ (b1 | b2) ^ rc;
    e[1] = b1 ^ (!b2 | b3);
    e[2] = b2 ^ (b3 & b4);
    e[3] = b3 ^ (b4 | b0);
    e[4] = b4 ^ (b0 & b1);
    // output row 1: theta, rho and pi into b, then chi
    let b0 = (a[3] ^ d3).rotate_left(28);
    let b1 = (a[9] ^ d4).rotate_left(20);
    let b2 = (a[10] ^ d0).rotate_left(3);
    let b3 = (a[16] ^ d1).rotate_left(45);
    let b4 = (a[22] ^ d2).rotate_left(61);
    e[5] = b0 ^ (b1 | !b2);
    e[6] = b1 ^ (b2 | b3);
    e[7] = b2 ^ (b3 & b4);
    e[8] = b3 ^ (b4 | b0);
    e[9] = b4 ^ (b0 & b1);
    // output row 2: theta, rho and pi into b, then chi
    let b0 = (a[1] ^ d1).rotate_left(1);
    let b1 = (a[7] ^ d2).rotate_left(6);
    let b2 = (a[13] ^ d3).rotate_left(25);
    let b3 = (a[19] ^ d4).rotate_left(8);
    let b4 = (a[20] ^ d0).rotate_left(18);
    e[10] = b0 ^ (!b1 | b2);
    e[11] = b1 ^ (b2 & b3);
    e[12] = b2 ^ (b3 | b4);
    e[13] = b3 ^ (b4 & b0);
    e[14] = b4 ^ (b0 | b1);
    // output row 3: theta, rho and pi into b, then chi
    let b0 = (a[4] ^ d4).rotate_left(27);
    let b1 = (a[5] ^ d0).rotate_left(36);
    let b2 = (a[11] ^ d1).rotate_left(10);
    let b3 = (a[17] ^ d2).rotate_left(15);
    let b4 = (a[23] ^ d3).rotate_left(56);
    e[15] = !(b0 ^ (b1 & b2));
    e[16] = b1 ^ (b2 | !b3);
    e[17] = b2 ^ (b3 | b4);
    e[18] = b3 ^ (b4 & b0);
    e[19] = b4 ^ (b0 | b1);
    // output row 4: theta, rho and pi into b, then chi
    let b0 = (a[2] ^ d2).rotate_left(62);
    let b1 = (a[8] ^ d3).rotate_left(55);
    let b2 = (a[14] ^ d4).rotate_left(39);
    let b3 = (a[15] ^ d0).rotate_left(41);
    let b4 = (a[21] ^ d1).rotate_left(2);
    e[20] = b0 ^ (b1 & b2);
    e[21] = b1 ^ (b2 | !b3);
    e[22] = b2 ^ (b3 | b4);
    e[23] = b3 ^ (b4 & b0);
    e[24] = b4 ^ (b0 | b1);
}

/// The lanes held complemented between rounds (see `round`).
const MASK: [usize; 8] = [1, 2, 6, 10, 11, 15, 17, 22];






/// Keccak-f[1600] as FIPS 202 writes it, with loops: the reference `permute` is tested against.
#[doc(hidden)]
pub fn permute_reference(a: &mut [u64; 25]) {
    for rc in RC {
        // theta: each lane takes the parity of two neighbouring columns
        let mut c = [0u64; 5];
        for x in 0..5 { c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]; }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 { a[x + 5 * y] ^= d; }
        }
        // rho and pi: rotate each lane and move (x, y) to (y, 2x + 3y)
        let mut b = [0u64; 25];
        for x in 0..5 {
            for y in 0..5 { b[y + 5 * ((2 * x + 3 * y) % 5)] = a[x + 5 * y].rotate_left(RHO[x + 5 * y]); }
        }
        // chi: the only non-linear step, along each row
        for y in 0..5 {
            for x in 0..5 { a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]); }
        }
        // iota
        a[0] ^= rc;
    }
}

/// One round of Keccak-f[1600] on a plain state, as `permute` performs it: complement the lanes in MASK, `round`,
/// complement them back. The Kani harness in crates/frccr-kani proves it equal to `round_reference` for every state
/// and every round constant; `permute` is MASK, 24 rounds, MASK, so it equals the loop form round by round.
#[doc(hidden)]
pub fn round_plain(a: &[u64; 25], rc: u64) -> [u64; 25] {
    let mut m = *a;
    for i in MASK { m[i] = !m[i]; }
    let mut e = [0u64; 25];
    round(&m, &mut e, rc);
    for i in MASK { e[i] = !e[i]; }
    e
}

/// One round of Keccak-f[1600] as FIPS 202 writes it (theta, rho and pi, chi, iota).
#[doc(hidden)]
pub fn round_reference(a: &mut [u64; 25], rc: u64) {
    let mut c = [0u64; 5];
    for x in 0..5 { c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]; }
    for x in 0..5 {
        let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        for y in 0..5 { a[x + 5 * y] ^= d; }
    }
    let mut b = [0u64; 25];
    for x in 0..5 {
        for y in 0..5 { b[y + 5 * ((2 * x + 3 * y) % 5)] = a[x + 5 * y].rotate_left(RHO[x + 5 * y]); }
    }
    for y in 0..5 {
        for x in 0..5 { a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]); }
    }
    a[0] ^= rc;
}

/// SHAKE256's rate: 1600 - 2 * 256 bits, 136 bytes or 17 lanes.
pub const RATE: usize = 136;

/// A SHAKE256 sponge in its absorbing phase. `pos` counts the bytes absorbed into the current block.
pub struct Shake256 { pub(crate) a: [u64; 25], pos: usize }

impl Default for Shake256 {
    fn default() -> Self { Self::new() }
}

impl Shake256 {
    pub fn new() -> Self { Shake256 { a: [0; 25], pos: 0 } }

    /// Absorb `data`: byte by byte to the next lane boundary, then a lane at a time.
    pub fn absorb(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            if self.pos % 8 == 0 && data.len() >= 8 && self.pos + 8 <= RATE {
                let (lane, rest) = data.split_at(8);
                let lane: [u8; 8] = lane.try_into().expect("invariant: split_at(8) gives eight bytes");
                self.a[self.pos / 8] ^= u64::from_le_bytes(lane);
                self.pos += 8;
                data = rest;
            } else {
                self.a[self.pos / 8] ^= u64::from(data[0]) << (8 * (self.pos % 8));
                self.pos += 1;
                data = &data[1..];
            }
            if self.pos == RATE { permute(&mut self.a); self.pos = 0; }
        }
    }

    /// FIPS 202 section 6.2: SHAKE's domain bits 1111 and the first padding bit make 0x1F; the last padding bit is
    /// the top bit of the block. Then the first block of output is ready in lanes 0 to 16.
    pub fn finish(mut self) -> Squeeze {
        self.a[self.pos / 8] ^= 0x1F << (8 * (self.pos % 8));
        self.a[(RATE - 1) / 8] ^= 0x80 << (8 * ((RATE - 1) % 8));
        permute(&mut self.a);
        Squeeze { a: self.a, lane: 0 }
    }
}

/// A SHAKE256 sponge in its squeezing phase, read a lane at a time.
pub struct Squeeze { a: [u64; 25], lane: usize }

impl Squeeze {
    /// The next 8 bytes of output, as a little-endian lane.
    pub fn lane(&mut self) -> u64 {
        if self.lane == RATE / 8 { permute(&mut self.a); self.lane = 0; }
        let v = self.a[self.lane];
        self.lane += 1;
        v
    }

    /// The next 64 bytes of output.
    pub fn bytes64(&mut self) -> [u8; 64] {
        let mut o = [0u8; 64];
        for k in 0..8 { o[8 * k..8 * k + 8].copy_from_slice(&self.lane().to_le_bytes()); }
        o
    }
}
