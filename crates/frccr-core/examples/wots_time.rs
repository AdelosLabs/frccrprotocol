//! How long a Winternitz quick-pay tree takes to build (1,024 one-time keys): cargo run --release -p frccr-core --example wots_time
fn main() {
    let (seed, label) = ([7u8; 32], [9u8; 32]);
    let t = std::time::Instant::now();
    let tree = frccr_core::guard::wots::tree(&seed, &label, 0);
    let ms = t.elapsed().as_secs_f64() * 1e3;
    println!("tree of {} leaves in {ms:.0} ms, root {:02x?}", 1u32 << frccr_core::guard::WOTS_HEIGHT, &frccr_core::guard::wots::root(&tree)[..4]);
}
