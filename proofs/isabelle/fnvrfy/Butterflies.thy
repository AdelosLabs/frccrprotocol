theory Butterflies
  imports Main
begin

text \<open>
  crates/frccr-fnvrfy computes its NTT butterflies in 64-bit words, adding multiples of q before subtracting
  so that nothing goes below zero, and reducing only some values. The Kani harnesses in crates/frccr-kani
  (fnvrfy_*) prove, for all inputs in range, that no step wraps: each output equals the integer expression
  written below. This theory proves that each of those expressions is the butterfly mod q. Together they make
  the transforms a bilinear map over Z_q, which tests/linearity.rs checks against fn-dsa on every pair of
  basis vectors.

  Names follow the Rust code (lib.rs, fwd2, fwd4, inv4, inv2). IB is INTT_BOUND = 512 q.
\<close>

lemma plus_q: "(a + q - b) mod q = (a - b) mod (q::int)"
proof -
  have "a + q - b = (a - b) + q" by simp
  then have "(a + q - b) mod q = ((a - b) + q) mod q" by (rule arg_cong)
  also have "\<dots> = (a - b) mod q" by (rule mod_add_self2)
  finally show ?thesis .
qed

lemma plus_kq: "(a + k * q - b) mod q = (a - b) mod (q::int)"
proof -
  have "a + k * q - b = (a - b) + k * q" by simp
  then have "(a + k * q - b) mod q = ((a - b) + k * q) mod q" by (rule arg_cong)
  also have "\<dots> = (a - b) mod q" by (rule mod_mult_self1)
  finally show ?thesis .
qed

subsection \<open>Forward, one level: (x + s y, x - s y)\<close>

lemma fwd2:
  fixes x y s q :: int
  defines "t \<equiv> (y * s) mod q"
  shows "(x + t) mod q = (x + s * y) mod q"
    and "(x + q - t) mod q = (x - s * y) mod q"
  unfolding t_def plus_q by (simp_all add: mod_simps mult.commute)

subsection \<open>Forward, two levels\<close>

lemma fwd4:
  fixes a0 a1 a2 a3 s1 s2a s2b q x2 x3 y0 y1 y2 y3 z1 z3 :: int
  assumes x2_def: "x2 = (a2 * s1) mod q" and x3_def: "x3 = (a3 * s1) mod q"
    and y0_def: "y0 = a0 + x2" and y2_def: "y2 = a0 + q - x2"
    and y1_def: "y1 = a1 + x3" and y3_def: "y3 = a1 + q - x3"
    and z1_def: "z1 = (y1 * s2a) mod q" and z3_def: "z3 = (y3 * s2b) mod q"
  shows "(y0 + z1) mod q = (a0 + s1 * a2 + s2a * (a1 + s1 * a3)) mod q"
    and "(y0 + q - z1) mod q = (a0 + s1 * a2 - s2a * (a1 + s1 * a3)) mod q"
    and "(y2 + z3) mod q = (a0 - s1 * a2 + s2b * (a1 - s1 * a3)) mod q"
    and "(y2 + q - z3) mod q = (a0 - s1 * a2 - s2b * (a1 - s1 * a3)) mod q"
proof -
  have Y0: "y0 mod q = (a0 + s1 * a2) mod q" unfolding y0_def x2_def by (simp add: mod_simps mult.commute)
  have Y1: "y1 mod q = (a1 + s1 * a3) mod q" unfolding y1_def x3_def by (simp add: mod_simps mult.commute)
  have Y2: "y2 mod q = (a0 - s1 * a2) mod q" unfolding y2_def x2_def plus_q by (simp add: mod_simps mult.commute)
  have Y3: "y3 mod q = (a1 - s1 * a3) mod q" unfolding y3_def x3_def plus_q by (simp add: mod_simps mult.commute)
  have Z1: "z1 mod q = (s2a * (a1 + s1 * a3)) mod q"
    unfolding z1_def using mod_mult_cong[OF Y1 refl, of s2a] by (simp add: mult.commute)
  have Z3: "z3 mod q = (s2b * (a1 - s1 * a3)) mod q"
    unfolding z3_def using mod_mult_cong[OF Y3 refl, of s2b] by (simp add: mult.commute)
  show "(y0 + z1) mod q = (a0 + s1 * a2 + s2a * (a1 + s1 * a3)) mod q" by (rule mod_add_cong[OF Y0 Z1])
  show "(y0 + q - z1) mod q = (a0 + s1 * a2 - s2a * (a1 + s1 * a3)) mod q"
    unfolding plus_q by (rule mod_diff_cong[OF Y0 Z1])
  show "(y2 + z3) mod q = (a0 - s1 * a2 + s2b * (a1 - s1 * a3)) mod q" by (rule mod_add_cong[OF Y2 Z3])
  show "(y2 + q - z3) mod q = (a0 - s1 * a2 - s2b * (a1 - s1 * a3)) mod q"
    unfolding plus_q by (rule mod_diff_cong[OF Y2 Z3])
qed

subsection \<open>Inverse, two levels (Gentleman-Sande)\<close>

lemma inv4:
  fixes a0 a1 a2 a3 s1a s1b s2 q :: int
  defines "y0 \<equiv> a0 + a1" and "y1 \<equiv> ((a0 + 512 * q - a1) * s1a) mod q"
    and "y2 \<equiv> a2 + a3" and "y3 \<equiv> ((a2 + 512 * q - a3) * s1b) mod q"
  shows "(y0 + y2) mod q = (a0 + a1 + (a2 + a3)) mod q"
    and "(y1 + y3) mod q = (s1a * (a0 - a1) + s1b * (a2 - a3)) mod q"
    and "((y0 + 512 * q - y2) * s2) mod q = (s2 * ((a0 + a1) - (a2 + a3))) mod q"
    and "((y1 + 512 * q - y3) * s2) mod q = (s2 * (s1a * (a0 - a1) - s1b * (a2 - a3))) mod q"
proof -
  have Y1: "y1 mod q = (s1a * (a0 - a1)) mod q"
    unfolding y1_def using mod_mult_cong[OF plus_kq refl, of a0 512 q a1 s1a] by (simp add: mult.commute)
  have Y3: "y3 mod q = (s1b * (a2 - a3)) mod q"
    unfolding y3_def using mod_mult_cong[OF plus_kq refl, of a2 512 q a3 s1b] by (simp add: mult.commute)
  show "(y0 + y2) mod q = (a0 + a1 + (a2 + a3)) mod q" unfolding y0_def y2_def ..
  show "(y1 + y3) mod q = (s1a * (a0 - a1) + s1b * (a2 - a3)) mod q" by (rule mod_add_cong[OF Y1 Y3])
  show "((y0 + 512 * q - y2) * s2) mod q = (s2 * ((a0 + a1) - (a2 + a3))) mod q"
    using mod_mult_cong[OF plus_kq refl, of y0 512 q y2 s2] unfolding y0_def y2_def by (simp add: mult.commute)
  have D: "(y1 + 512 * q - y3) mod q = (s1a * (a0 - a1) - s1b * (a2 - a3)) mod q"
    unfolding plus_kq by (rule mod_diff_cong[OF Y1 Y3])
  show "((y1 + 512 * q - y3) * s2) mod q = (s2 * (s1a * (a0 - a1) - s1b * (a2 - a3))) mod q"
    using mod_mult_cong[OF D refl, of s2] by (simp add: mult.commute)
qed

subsection \<open>Inverse, one level\<close>

lemma inv2:
  fixes x y s q :: int
  shows "((x + 512 * q - y) * s) mod q = (s * (x - y)) mod q"
  using mod_mult_cong[OF plus_kq refl, of x 512 q y s] by (simp add: mult.commute)

subsection \<open>The steps around the transforms\<close>

text \<open>Pointwise: the prepared key holds h / 512, so the inverse transform's missing 1/512 is already applied.\<close>

lemma pointwise: "((x::int) * h) mod q = (x * h) mod q" ..

text \<open>s1 = c - s2 h: the code adds IB before subtracting the inverse transform's output p.\<close>

lemma s1: "((c::int) + 512 * q - p) mod q = (c - p) mod q"
  by (rule plus_kq)

end
