theory Lifetime
  imports FRCCR_QROM.Stopped_Target
begin

text \<open>Lifetime accounting (Lie and Marsh, Cor. 3). Every attempt \<open>u\<close> has its own cut, recorded in component \<open>u\<close>
  of one register \<open>Tall\<close> that holds the record of all cuts. The adversary wins if its output hits a fresh target
  of some attempt, judged at that attempt's own cut. The bound is the sum of the per-attempt bounds.\<close>

lemma sum_union_le:
  fixes f :: \<open>'a \<Rightarrow> real\<close>
  assumes \<open>finite U\<close> \<open>\<And>u. finite (W u)\<close> \<open>\<And>x. f x \<ge> 0\<close>
  shows \<open>sum f (\<Union>u\<in>U. W u) \<le> (\<Sum>u\<in>U. sum f (W u))\<close>
  using assms(1)
proof (induction U)
  case empty
  then show ?case
    by simp
next
  case (insert a U)
  have fin: \<open>finite (\<Union>u\<in>U. W u)\<close>
    using insert assms(2) by blast
  have \<open>sum f (\<Union>u\<in>insert a U. W u) = sum f (W a \<union> (\<Union>u\<in>U. W u))\<close>
    by simp
  also have \<open>\<dots> = sum f (W a) + sum f (\<Union>u\<in>U. W u) - sum f (W a \<inter> (\<Union>u\<in>U. W u))\<close>
    by (rule sum_Un) (use fin assms(2) in auto)
  also have \<open>\<dots> \<le> sum f (W a) + sum f (\<Union>u\<in>U. W u)\<close>
    using assms(3) by (simp add: sum_nonneg)
  also have \<open>\<dots> \<le> sum f (W a) + (\<Sum>u\<in>U. sum f (W u))\<close>
    using insert by simp
  finally show ?case
    using insert by simp
qed

lemma three_squares:
  fixes a b c :: real
  shows \<open>(a + b + c)\<^sup>2 \<le> 3 * (a\<^sup>2 + b\<^sup>2 + c\<^sup>2)\<close>
proof -
  have h: \<open>0 \<le> (a - b)\<^sup>2 + (b - c)\<^sup>2 + (a - c)\<^sup>2\<close>
    by simp
  then show ?thesis
    unfolding power2_eq_square by (auto simp: algebra_simps)
qed

context compressed_oracle begin

lemma function_at_selfbutter:
  \<open>function_at u (selfbutter (ket t)) = Proj (ket_invariant {f. f u = t})\<close>
proof -
  have \<open>function_at u (selfbutter (ket t)) = function_at u (Proj (ket_invariant {t}))\<close>
    by (simp add: Proj_ket_invariant_butterfly)
  also have \<open>\<dots> = Proj (lift_invariant (function_at u) (ket_invariant {t}))\<close>
    by (simp add: Proj_lift_invariant)
  also have \<open>\<dots> = Proj (ket_invariant {f. f u = t})\<close>
    by (simp add: lift_invariant_function_at_ket_inv)
  finally show ?thesis .
qed

lemma measurement_sum_branches:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>compatible A T\<close>
  shows \<open>(\<Sum>f\<in>F. measurement_probability A (T (selfbutter (ket f)) *\<^sub>V \<psi>) x)
       = measurement_probability A (T (Proj (ket_invariant F)) *\<^sub>V \<psi>) x\<close>
proof -
  have [register]: \<open>register A\<close> \<open>register T\<close>
    using assms compatible_register1 compatible_register2 by blast+
  define w where \<open>w = A (proj (ket x)) *\<^sub>V \<psi>\<close>
  have each: \<open>measurement_probability A (T (selfbutter (ket f)) *\<^sub>V \<psi>) x = measurement_probability T w f\<close> for f
  proof -
    have \<open>A (proj (ket x)) *\<^sub>V (T (proj (ket f)) *\<^sub>V \<psi>) = T (proj (ket f)) *\<^sub>V (A (proj (ket x)) *\<^sub>V \<psi>)\<close>
      by (rule commute_apply, rule swap_registers) simp
    then show ?thesis
      by (simp add: measurement_probability_def w_def butterfly_eq_proj)
  qed
  have \<open>(\<Sum>f\<in>F. measurement_probability A (T (selfbutter (ket f)) *\<^sub>V \<psi>) x) = (\<Sum>f\<in>F. measurement_probability T w f)\<close>
    by (simp add: each)
  also have \<open>\<dots> = (norm (T (Proj (ket_invariant F)) *\<^sub>V w))\<^sup>2\<close>
    by (rule measurement_probability_sum) simp_all
  also have \<open>T (Proj (ket_invariant F)) *\<^sub>V w = A (proj (ket x)) *\<^sub>V (T (Proj (ket_invariant F)) *\<^sub>V \<psi>)\<close>
    unfolding w_def by (rule commute_apply, rule swap_registers) simp
  finally show ?thesis
    by (simp add: measurement_probability_def)
qed

lemma marginal_function_at:
  fixes Tall :: \<open>('u::finite \<Rightarrow> 't::finite) update \<Rightarrow> 'mem update\<close>
    and A :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>compatible A Tall\<close>
  shows \<open>(\<Sum>xf\<in>{(x,f). P x (f u)}. measurement_probability (A;Tall) \<psi> xf)
       = (\<Sum>xt\<in>{(x,t). P x t}. measurement_probability (A;Tall \<circ> function_at u) \<psi> xt)\<close>
proof -
  have [register]: \<open>compatible A (Tall \<circ> function_at u)\<close>
    by simp
  define g where \<open>g f x = measurement_probability A (Tall (selfbutter (ket f)) *\<^sub>V \<psi>) x\<close> for f x
  have \<open>(\<Sum>xf\<in>{(x,f). P x (f u)}. measurement_probability (A;Tall) \<psi> xf) = (\<Sum>f\<in>UNIV. \<Sum>x\<in>{x. P x (f u)}. g f x)\<close>
    by (simp add: sum_pairs_by_snd measurement_probability_pair_branch g_def)
  also have \<open>\<dots> = (\<Sum>t\<in>UNIV. \<Sum>f\<in>{f. f \<in> UNIV \<and> f u = t}. \<Sum>x\<in>{x. P x (f u)}. g f x)\<close>
    by (rule sum.group[symmetric]) auto
  also have \<open>\<dots> = (\<Sum>t\<in>UNIV. \<Sum>f\<in>{f. f u = t}. \<Sum>x\<in>{x. P x t}. g f x)\<close>
    by (intro sum.cong) auto
  also have \<open>\<dots> = (\<Sum>t\<in>UNIV. \<Sum>x\<in>{x. P x t}. \<Sum>f\<in>{f. f u = t}. g f x)\<close>
    by (intro sum.cong refl sum.swap)
  also have \<open>\<dots> = (\<Sum>t\<in>UNIV. \<Sum>x\<in>{x. P x t}. measurement_probability A ((Tall \<circ> function_at u) (selfbutter (ket t)) *\<^sub>V \<psi>) x)\<close>
    by (intro sum.cong refl) (simp add: g_def measurement_sum_branches function_at_selfbutter)
  also have \<open>\<dots> = (\<Sum>xt\<in>{(x,t). P x t}. measurement_probability (A;Tall \<circ> function_at u) \<psi> xt)\<close>
    by (simp add: sum_pairs_by_snd measurement_probability_pair_branch)
  finally show ?thesis .
qed

theorem lifetime_search:
  fixes program :: \<open>('mem, 'x, 'y) program\<close>
    and adv_output :: \<open>'x update \<Rightarrow> 'mem update\<close>
    and Tall :: \<open>('u::finite \<Rightarrow> 't::finite) update \<Rightarrow> 'mem update\<close>
    and cut_at :: \<open>'u \<Rightarrow> 't \<Rightarrow> nat\<close>
    and B :: \<open>'u \<Rightarrow> 't \<Rightarrow> 'x \<Rightarrow> 'y set\<close>
    and initial_state
  assumes [iff]: \<open>valid_program program\<close>
  assumes norm1: \<open>norm initial_state = 1\<close>
  assumes [register]: \<open>compatible adv_output Tall\<close>
  assumes card_B: \<open>\<And>u t x. card (B u t x) \<le> k\<close>
  assumes cut_le: \<open>\<And>u t. cut_at u t \<le> length program\<close>
  assumes keeps: \<open>\<And>u t j. cut_at u t \<le> j \<Longrightarrow> j < length program \<Longrightarrow> step_keeps (Tall \<circ> function_at u) t (program ! j)\<close>
  defines \<open>\<beta> \<equiv> \<lambda>u. L2_set (\<lambda>t. dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
        (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V exec_program_with query' (lift_program Fst (take (cut_at u t) program))
                      ((initial_state \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty))) UNIV\<close>
  shows \<open>(\<Sum>h\<in>UNIV. \<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}. measurement_probability (adv_output;Tall) (exec_program h program initial_state) xf) / CARD('x \<Rightarrow> 'y)
       \<le> (\<Sum>u\<in>UNIV. (\<beta> u + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2)\<close>
proof -
  have [register]: \<open>compatible adv_output (Tall \<circ> function_at u)\<close> for u
    by simp
  define S where \<open>S h u = (\<Sum>xt\<in>{(x,t). h x \<in> B u t x}. measurement_probability (adv_output;Tall \<circ> function_at u) (exec_program h program initial_state) xt)\<close> for h u
  have per_u: \<open>(\<Sum>h\<in>UNIV. S h u) / CARD('x \<Rightarrow> 'y) \<le> (\<beta> u + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close> for u
    unfolding S_def \<beta>_def
    by (rule stopped_target_search[where cut_at=\<open>cut_at u\<close> and B=\<open>B u\<close>]) (use norm1 card_B cut_le keeps in auto)
  have union: \<open>(\<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}. measurement_probability (adv_output;Tall) (exec_program h program initial_state) xf)
      \<le> (\<Sum>u\<in>UNIV. S h u)\<close> for h
  proof -
    have \<open>{(x,f). \<exists>u. h x \<in> B u (f u) x} = (\<Union>u\<in>UNIV. {(x,f). h x \<in> B u (f u) x})\<close>
      by auto
    then have \<open>(\<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}. measurement_probability (adv_output;Tall) (exec_program h program initial_state) xf)
      \<le> (\<Sum>u\<in>UNIV. \<Sum>xf\<in>{(x,f). h x \<in> B u (f u) x}. measurement_probability (adv_output;Tall) (exec_program h program initial_state) xf)\<close>
      by (simp only:) (rule sum_union_le, auto simp: measurement_probability_def)
    also have \<open>\<dots> = (\<Sum>u\<in>UNIV. S h u)\<close>
      unfolding S_def by (intro sum.cong refl marginal_function_at) simp
    finally show ?thesis .
  qed
  have \<open>(\<Sum>h\<in>UNIV. \<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}. measurement_probability (adv_output;Tall) (exec_program h program initial_state) xf)
      \<le> (\<Sum>h\<in>UNIV. \<Sum>u\<in>UNIV. S h u)\<close>
    by (rule sum_mono) (rule union)
  also have \<open>\<dots> = (\<Sum>u\<in>UNIV. \<Sum>h\<in>UNIV. S h u)\<close>
    by (rule sum.swap)
  finally have \<open>(\<Sum>h\<in>UNIV. \<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}. measurement_probability (adv_output;Tall) (exec_program h program initial_state) xf) / CARD('x \<Rightarrow> 'y)
      \<le> (\<Sum>u\<in>UNIV. \<Sum>h\<in>UNIV. S h u) / CARD('x \<Rightarrow> 'y)\<close>
    by (rule divide_right_mono) simp
  also have \<open>\<dots> = (\<Sum>u\<in>UNIV. (\<Sum>h\<in>UNIV. S h u) / CARD('x \<Rightarrow> 'y))\<close>
    by (rule sum_divide_distrib)
  also have \<open>\<dots> \<le> (\<Sum>u\<in>UNIV. (\<beta> u + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2)\<close>
    by (rule sum_mono) (rule per_u)
  finally show ?thesis .
qed

text \<open>The same bound in Lie and Marsh's shape: three times the pre-cut bad norms, plus a query term and an
  output-recording term per attempt.\<close>

lemma split_attempt_term:
  fixes \<beta> :: real and q k :: nat
  shows \<open>(\<beta> + (5 * (real q + 1) * sqrt k + 6) / sqrt N)\<^sup>2 \<le> 3 * \<beta>\<^sup>2 + 75 * (real q + 1)\<^sup>2 * k / N + 108 / N\<close>
proof -
  have sq1: \<open>(5 * (real q + 1) * sqrt k / sqrt N)\<^sup>2 = 25 * (real q + 1)\<^sup>2 * k / N\<close>
    unfolding power_divide power_mult_distrib by simp
  have sq2: \<open>(6 / sqrt N)\<^sup>2 = 36 / N\<close>
    by (simp add: power_divide)
  have \<open>(\<beta> + (5 * (real q + 1) * sqrt k + 6) / sqrt N)\<^sup>2 = (\<beta> + 5 * (real q + 1) * sqrt k / sqrt N + 6 / sqrt N)\<^sup>2\<close>
    by (simp add: add_divide_distrib add.assoc)
  also have \<open>\<dots> \<le> 3 * (\<beta>\<^sup>2 + (5 * (real q + 1) * sqrt k / sqrt N)\<^sup>2 + (6 / sqrt N)\<^sup>2)\<close>
    by (rule three_squares)
  also have \<open>\<dots> = 3 * \<beta>\<^sup>2 + 75 * (real q + 1)\<^sup>2 * k / N + 108 / N\<close>
    unfolding sq1 sq2 by (simp add: algebra_simps add_divide_distrib)
  finally show ?thesis .
qed

corollary lifetime_search_split:
  fixes \<beta> :: \<open>'u::finite \<Rightarrow> real\<close> and q k :: nat
  assumes \<open>P \<le> (\<Sum>u\<in>UNIV. (\<beta> u + (5 * (real q + 1) * sqrt k + 6) / sqrt N)\<^sup>2)\<close>
  shows \<open>P \<le> 3 * (\<Sum>u\<in>UNIV. (\<beta> u)\<^sup>2) + CARD('u) * (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
proof -
  have \<open>(\<Sum>u\<in>UNIV. (\<beta> u + (5 * (real q + 1) * sqrt k + 6) / sqrt N)\<^sup>2)
      \<le> (\<Sum>u\<in>UNIV. 3 * (\<beta> u)\<^sup>2 + (75 * (real q + 1)\<^sup>2 * k / N + 108 / N))\<close>
  proof (rule sum_mono)
    fix u
    show \<open>(\<beta> u + (5 * (real q + 1) * sqrt k + 6) / sqrt N)\<^sup>2 \<le> 3 * (\<beta> u)\<^sup>2 + (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
      using split_attempt_term[of \<open>\<beta> u\<close> q k] by linarith
  qed
  also have \<open>\<dots> = 3 * (\<Sum>u\<in>UNIV. (\<beta> u)\<^sup>2) + CARD('u) * (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
    by (simp add: sum.distrib sum_distrib_left)
  finally show ?thesis
    using assms by linarith
qed

end (* context compressed_oracle *)

end
