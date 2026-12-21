//! Timing test for the functions that handle the owner key and attempt secrets, in the style of dudect (Reparaz,
//! Balasch and Verbauwhede, 2017). Two classes of input, one fixed and one random, are timed in random order; Welch's
//! t statistic on the cropped samples stays below 4.5 when timing does not depend on the secret. This is evidence,
//! not a proof. Run with:
//!
//!   cargo test --release -p frccr-core --test ct_dudect -- --ignored --nocapture

use frccr_core as fr;
use std::hint::black_box;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn fill(&mut self, b: &mut [u8]) { for x in b.iter_mut() { *x = self.next() as u8; } }
}

/// Welch's t between the two classes, after dropping each class's slowest 10% (interrupts, cache misses).
fn welch(a: &mut Vec<f64>, b: &mut Vec<f64>) -> f64 {
    let crop = |v: &mut Vec<f64>| { v.sort_by(|x, y| x.partial_cmp(y).unwrap()); v.truncate(v.len() * 9 / 10); };
    crop(a); crop(b);
    let stats = |v: &[f64]| { let n = v.len() as f64; let m = v.iter().sum::<f64>() / n; (m, v.iter().map(|x| (x - m).powi(2)).sum::<f64>() / (n - 1.0), n) };
    let ((ma, va, na), (mb, vb, nb)) = (stats(a), stats(b));
    (ma - mb) / (va / na + vb / nb).sqrt()
}

fn measure(name: &str, samples: usize, mut f: impl FnMut(&[u8; 64]) -> u8) -> f64 {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ Instant::now().elapsed().as_nanos() as u64 | 1);
    let fixed = [0u8; 64];
    let (mut a, mut b) = (Vec::with_capacity(samples), Vec::with_capacity(samples));
    let mut input = [0u8; 64];
    for _ in 0..samples {
        let class = rng.next() & 1;
        if class == 0 { input = fixed; } else { rng.fill(&mut input); }
        let t = Instant::now();
        for _ in 0..8 { black_box(f(black_box(&input))); }
        let d = t.elapsed().as_nanos() as f64;
        if class == 0 { a.push(d) } else { b.push(d) }
    }
    let t = welch(&mut a, &mut b);
    println!("{name:<12} |t| = {:.2} over {samples} samples", t.abs());
    t.abs()
}

#[test]
#[ignore]
fn secret_handling_takes_the_same_time_for_any_key() {
    let ctx = fr::Ctx { params_hash: [1; 48], cluster: [2; 32], program: [3; 32], label: [4; 32], epoch: 1, track: 0, i: 7, j: 9 };
    let n = 200_000;
    let mut worst: f64 = 0.0;
    worst = worst.max(measure("label", n, |k| fr::label(k)[0]));
    worst = worst.max(measure("secret", n, |k| fr::secret(k, &ctx)[0]));
    worst = worst.max(measure("seed_keys", n, |k| { let s: [u8; 32] = k[..32].try_into().unwrap(); fr::seed_keys(&s).0[0] }));
    worst = worst.max(measure("head", n, |k| { let s: [u8; 48] = k[..48].try_into().unwrap(); fr::head(&ctx, &s)[0] }));
    worst = worst.max(measure("commitment", n, |k| { let s: [u8; 48] = k[..48].try_into().unwrap(); fr::commitment(&ctx, b"action", &s)[0] }));
    assert!(worst < 4.5, "timing depends on the secret (|t| = {worst:.2})");
}
