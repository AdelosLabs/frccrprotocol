theory Key_Sqrt
  imports Key_Hybrid
begin

text \<open>The key term without the square-root loss. \<open>keyed_oracle_indistinguishable\<close> turns a distance between states
  into a difference of probabilities, \<open>|P(a) - P(b)| \<le> 2 \<parallel>a - b\<parallel>\<close>, and so pays \<open>4q/\<surd>K\<close>. For an event, the square
  roots of the probabilities are 1-Lipschitz in the state, \<open>\<surd>P(a) \<le> \<surd>P(b) + \<parallel>a - b\<parallel>\<close>. Averaged over keys and
  oracles with Minkowski's inequality and the same hybrid sum as before, this gives

    \<open>\<surd>P_real \<le> \<surd>P_ideal + 2q/\<surd>K\<close>,   that is,   \<open>P_real \<le> (\<surd>P_ideal + 2q/\<surd>K)\<^sup>2\<close>.

  When \<open>P_ideal\<close> is small (a forgery), the key costs \<open>4q\<^sup>2/K\<close> plus a cross term \<open>4q\<surd>P_ideal/\<surd>K\<close>, instead of
  \<open>4q/\<surd>K\<close>.\<close>

lemma event_sqrt_le:
  fixes R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>register R\<close>
  shows \<open>sqrt (\<Sum>x\<in>E. measurement_probability R a x) \<le> sqrt (\<Sum>x\<in>E. measurement_probability R b x) + norm (a - b)\<close>
proof -
  define P where \<open>P = R (Proj (ket_invariant E))\<close>
  have nP: \<open>norm (P *\<^sub>V v) \<le> norm v\<close> for v
  proof -
    have \<open>norm (P *\<^sub>V v) \<le> norm P * norm v\<close>
      by (rule norm_cblinfun)
    also have \<open>norm P \<le> 1\<close>
      by (simp add: P_def register_norm norm_Proj_leq1)
    then have \<open>norm P * norm v \<le> 1 * norm v\<close>
      by (intro mult_right_mono) auto
    finally show ?thesis
      by simp
  qed
  have pa: \<open>sqrt (\<Sum>x\<in>E. measurement_probability R a x) = norm (P *\<^sub>V a)\<close>
    by (simp add: P_def measurement_probability_sum)
  have pb: \<open>sqrt (\<Sum>x\<in>E. measurement_probability R b x) = norm (P *\<^sub>V b)\<close>
    by (simp add: P_def measurement_probability_sum)
  have \<open>norm (P *\<^sub>V a) \<le> norm (P *\<^sub>V b) + norm (P *\<^sub>V a - P *\<^sub>V b)\<close>
    using norm_triangle_ineq2[of \<open>P *\<^sub>V a\<close> \<open>P *\<^sub>V b\<close>] by simp
  also have \<open>norm (P *\<^sub>V a - P *\<^sub>V b) = norm (P *\<^sub>V (a - b))\<close>
    by (simp add: cblinfun.diff_right)
  also have \<open>\<dots> \<le> norm (a - b)\<close>
    by (rule nP)
  finally show ?thesis
    by (simp add: pa pb)
qed

lemma sum_pairs:
  \<open>(\<Sum>i\<in>(UNIV :: ('a::finite \<times> 'b::finite) set). f (fst i) (snd i)) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. f a b)\<close>
  by (simp add: sum.cartesian_product UNIV_Times_UNIV[symmetric] case_prod_beta del: UNIV_Times_UNIV)

theorem keyed_oracle_sqrt:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and realo mid :: \<open>'k \<Rightarrow> ('x \<Rightarrow> 'y::{finite,ab_group_add}) \<Rightarrow> ('x \<Rightarrow> 'y)\<close>
    and R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes vp: \<open>valid_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes [register]: \<open>register R\<close>
  assumes agree: \<open>\<And>k h x. x \<notin> S k \<Longrightarrow> mid k h x = h x\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  assumes relabel: \<open>\<And>k. \<exists>\<pi>. bij \<pi> \<and> (\<forall>h. realo k (\<pi> h) = mid k h)\<close>
  shows \<open>sqrt ((\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo k h) p \<psi>) x) / (CARD('k) * CARD('x \<Rightarrow> 'y)))
       \<le> sqrt ((\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y))
         + 2 * real (query_count p) / sqrt CARD('k)\<close>
proof -
  define F where \<open>F g = (\<Sum>x\<in>E. measurement_probability R (exec_program g p \<psi>) x)\<close> for g
  define d where \<open>d k h = norm (exec_program (mid k h) p \<psi> - exec_program h p \<psi>)\<close> for k h
  define K :: real where \<open>K = CARD('k)\<close>
  define M :: real where \<open>M = CARD('x \<Rightarrow> 'y)\<close>
  define q :: real where \<open>q = real (query_count p)\<close>
  define I where \<open>I = (UNIV :: 'k set) \<times> (UNIV :: ('x \<Rightarrow> 'y) set)\<close>
  have K0: \<open>K > 0\<close> and M0: \<open>M > 0\<close> and q0: \<open>q \<ge> 0\<close>
    by (simp_all add: K_def M_def q_def)
  have finI: \<open>finite I\<close>
    by (simp add: I_def)
  have F0: \<open>F g \<ge> 0\<close> for g
    by (simp add: F_def sum_nonneg measurement_probability_nonneg)
  have re: \<open>(\<Sum>h\<in>UNIV. F (realo k h)) = (\<Sum>h\<in>UNIV. F (mid k h))\<close> for k
  proof -
    obtain \<pi> where \<pi>: \<open>bij \<pi>\<close> \<open>\<And>h. realo k (\<pi> h) = mid k h\<close>
      using relabel by blast
    have \<open>(\<Sum>h\<in>UNIV. F (mid k h)) = (\<Sum>h\<in>UNIV. F (realo k (\<pi> h)))\<close>
      by (simp add: \<pi>(2))
    also have \<open>\<dots> = (\<Sum>h\<in>UNIV. F (realo k h))\<close>
      using sum.reindex_bij_betw[of \<pi> UNIV UNIV \<open>\<lambda>h. F (realo k h)\<close>] \<pi>(1) by (simp add: bij_betw_def)
    finally show ?thesis
      by simp
  qed
  text \<open>The hybrid sum, for each oracle.\<close>
  have hyb: \<open>(\<Sum>k\<in>UNIV. (d k h)\<^sup>2) \<le> 4 * q\<^sup>2\<close> for h
    unfolding d_def q_def
    by (rule key_hybrid[OF valid_contractive[OF vp] n1, where S=S and mid=\<open>\<lambda>k. mid k h\<close> and h=h])
      (simp_all add: agree disj)
  text \<open>Pointwise: the square roots are 1-Lipschitz.\<close>
  have pt: \<open>sqrt (F (mid k h)) \<le> sqrt (F h) + d k h\<close> for k h
    unfolding F_def d_def by (rule event_sqrt_le) simp
  have sq: \<open>F (mid k h) \<le> (sqrt (F h) + d k h)\<^sup>2\<close> for k h
  proof -
    have \<open>F (mid k h) = (sqrt (F (mid k h)))\<^sup>2\<close>
      using F0 by simp
    also have \<open>\<dots> \<le> (sqrt (F h) + d k h)\<^sup>2\<close>
      using pt[of k h] F0[of \<open>mid k h\<close>] by (intro power_mono) auto
    finally show ?thesis .
  qed
  text \<open>Minkowski over all pairs of key and oracle.\<close>
  have real_sum: \<open>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) = (\<Sum>i\<in>I. F (mid (fst i) (snd i)))\<close>
    by (simp add: re I_def sum.cartesian_product case_prod_beta)
  have \<open>sqrt (\<Sum>i\<in>I. F (mid (fst i) (snd i))) \<le> L2_set (\<lambda>i. sqrt (F (snd i)) + d (fst i) (snd i)) I\<close>
    unfolding L2_set_def by (intro real_sqrt_le_mono sum_mono sq)
  also have \<open>\<dots> \<le> L2_set (\<lambda>i. sqrt (F (snd i))) I + L2_set (\<lambda>i. d (fst i) (snd i)) I\<close>
    by (rule L2_set_triangle_ineq)
  also have \<open>L2_set (\<lambda>i. sqrt (F (snd i))) I = sqrt (K * (\<Sum>h\<in>UNIV. F h))\<close>
  proof -
    have \<open>(\<Sum>i\<in>I. (sqrt (F (snd i)))\<^sup>2) = (\<Sum>i\<in>I. F (snd i))\<close>
      using F0 by simp
    also have \<open>\<dots> = (\<Sum>k\<in>(UNIV::'k set). \<Sum>h\<in>UNIV. F h)\<close>
      unfolding I_def UNIV_Times_UNIV using sum_pairs[of \<open>\<lambda>k h. F h\<close>] by simp
    finally have \<open>(\<Sum>i\<in>I. (sqrt (F (snd i)))\<^sup>2) = (\<Sum>k\<in>(UNIV::'k set). \<Sum>h\<in>UNIV. F h)\<close> .
    then show ?thesis
      by (simp add: L2_set_def K_def)
  qed
  also have \<open>L2_set (\<lambda>i. d (fst i) (snd i)) I \<le> sqrt (M * (4 * q\<^sup>2))\<close>
  proof -
    have \<open>(\<Sum>i\<in>I. (d (fst i) (snd i))\<^sup>2) = (\<Sum>k\<in>(UNIV::'k set). \<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). (d k h)\<^sup>2)\<close>
      unfolding I_def UNIV_Times_UNIV using sum_pairs[of \<open>\<lambda>k h. (d k h)\<^sup>2\<close>] by simp
    also have \<open>\<dots> = (\<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). \<Sum>k\<in>UNIV. (d k h)\<^sup>2)\<close>
      by (rule sum.swap)
    also have \<open>\<dots> \<le> (\<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). 4 * q\<^sup>2)\<close>
      by (rule sum_mono) (rule hyb)
    also have \<open>\<dots> = M * (4 * q\<^sup>2)\<close>
      by (simp add: M_def)
    finally show ?thesis
      unfolding L2_set_def by (rule real_sqrt_le_mono)
  qed
  finally have main: \<open>sqrt (\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) \<le> sqrt (K * (\<Sum>h\<in>UNIV. F h)) + sqrt (M * (4 * q\<^sup>2))\<close>
    by (simp add: real_sum)
  text \<open>Normalise by the number of keys and oracles.\<close>
  have KM: \<open>sqrt (K * M) > 0\<close>
    using K0 M0 by simp
  have \<open>sqrt ((\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) / (K * M)) = sqrt (\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) / sqrt (K * M)\<close>
    by (simp add: real_sqrt_divide)
  also have \<open>\<dots> \<le> (sqrt (K * (\<Sum>h\<in>UNIV. F h)) + sqrt (M * (4 * q\<^sup>2))) / sqrt (K * M)\<close>
    using main KM by (intro divide_right_mono) auto
  also have \<open>\<dots> = sqrt ((\<Sum>h\<in>UNIV. F h) / M) + 2 * q / sqrt K\<close>
  proof -
    have a: \<open>sqrt (K * (\<Sum>h\<in>UNIV. F h)) / sqrt (K * M) = sqrt ((\<Sum>h\<in>UNIV. F h) / M)\<close>
      using K0 M0 by (simp add: real_sqrt_mult real_sqrt_divide)
    have b: \<open>sqrt (M * (4 * q\<^sup>2)) / sqrt (K * M) = 2 * q / sqrt K\<close>
    proof -
      have \<open>sqrt (M * (4 * q\<^sup>2)) = sqrt M * (2 * q)\<close>
        using q0 M0 by (simp add: real_sqrt_mult)
      then show ?thesis
        using K0 M0 by (simp add: real_sqrt_mult)
    qed
    show ?thesis
      by (simp add: add_divide_distrib a b)
  qed
  finally show ?thesis
    by (simp add: F_def K_def M_def q_def)
qed

end
