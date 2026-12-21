//! Constant-time check by taint, in the style of ctgrind (Langley, 2010) and TIMECOP (SUPERCOP): the owner key and
//! secrets are marked undefined for Valgrind's memcheck, which then reports every branch and every memory index that
//! depends on them. Unlike the timing test (tests/ct_dudect.rs) this covers every instruction on the path, though
//! only the paths this input takes, and only the compiled code for this target.
//!
//!   cargo build --release -p frccr-core --example ct_valgrind
//!   valgrind --error-exitcode=1 target/release/examples/ct_valgrind clean     # expect exit 0, no errors
//!   valgrind --error-exitcode=1 target/release/examples/ct_valgrind control   # expect errors: a deliberate leak
//!
//! Outside Valgrind the client request below is six instructions that change nothing, and the program just runs.

use frccr_core as fr;
use std::hint::black_box;

/// Valgrind client request on x86_64 (valgrind.h, VALGRIND_DO_CLIENT_REQUEST_EXPR): the four rotations of rdi add
/// up to 128 bits, so rdi is unchanged, and `xchg rbx, rbx` is the marker the emulator looks for.
#[cfg(target_arch = "x86_64")]
fn client_request(req: u64, addr: *const u8, len: usize) {
    let args: [u64; 6] = [req, addr as u64, len as u64, 0, 0, 0];
    let mut res: u64 = 0;
    // nosemgrep: unsafe-usage (the client request is an instruction sequence; nothing else here is unsafe)
    unsafe {
        core::arch::asm!(
            "rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
            inout("rdx") res, in("rax") args.as_ptr(), out("rdi") _, options(nostack),
        );
    }
    black_box(res);
}

const MAKE_MEM_UNDEFINED: u64 = 0x4d43_0001; // ('M' << 24 | 'C' << 16) + 1
const MAKE_MEM_DEFINED: u64 = 0x4d43_0002;
fn secret<T>(x: &T) { client_request(MAKE_MEM_UNDEFINED, x as *const T as *const u8, core::mem::size_of::<T>()) }
/// Outputs are public (they go on chain), so they are declassified before anything looks at them.
fn public<T>(x: &T) { client_request(MAKE_MEM_DEFINED, x as *const T as *const u8, core::mem::size_of::<T>()) }

fn main() {
    // nosemgrep: args (a test mode switch, "clean" or "control"; it selects no path and no privilege)
    let mode = std::env::args().nth(1).unwrap_or_else(|| "clean".into());
    let ctx = fr::Ctx { params_hash: [1; 48], cluster: [2; 32], program: [3; 32], label: [4; 32], epoch: 1, track: 0, i: 7, j: 9 };
    let mut key: fr::Key = [0x5a; fr::KEY_LEN];
    let mut seed = [0x33u8; 32];
    let mut s = [0x77u8; 48];
    secret(&key); secret(&seed); secret(&s);

    if mode == "control" {
        // a table lookup and a branch on a key byte: both must be reported
        let table = [0u8; 256];
        let x = black_box(table[key[0] as usize]);
        if key[1] > 0x40 { println!("leak {x}"); }
        return;
    }

    let mut out: Vec<u8> = Vec::new();
    let l = fr::label(&key); public(&l); out.extend_from_slice(&l);
    let (a, b) = fr::seed_keys(&seed); public(&a); public(&b); out.extend_from_slice(&a[..8]); out.extend_from_slice(&b[..8]);
    let sc = fr::secret(&key, &ctx); public(&sc); out.extend_from_slice(&sc);
    let h = fr::head(&ctx, &s); public(&h); out.extend_from_slice(&h);
    let c = fr::commitment(&ctx, b"action", &s); public(&c); out.extend_from_slice(&c);
    key[0] ^= 1; seed[0] ^= 1; s[0] ^= 1; black_box((&key, &seed, &s));
    println!("ran label, seed_keys, secret, head, commitment: {} public bytes, first {:02x}", out.len(), out[0]);
}
