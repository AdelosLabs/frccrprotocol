theory Key_Additive
  imports Key_Mult
begin

text \<open>The key term for all honest accounts at once, in additive form.
  \<open>keyed_oracle_sqrt_accounts\<close> bounds the square roots of the two probabilities. Since both are probabilities,
  that gives \<open>P_real \<le> P_ideal + 6 q \<surd>(U/K)\<close>, where the earlier additive form had \<open>4 q U / \<surd>K\<close>: the accounts
  enter under a square root.\<close>

subsection \<open>Programs do not increase the norm, so the probabilities are at most one\<close>

lemma norm_exec_program_step_le:
  assumes \<open>valid_program_step s\<close>
  shows \<open>norm (exec_program_step h s \<psi>) \<le> norm \<psi>\<close>
proof (cases s)
  case (ProgramStep U)
  with assms have \<open>isometry U\<close> by simp
  then show ?thesis by (simp add: ProgramStep isometry_preserves_norm)
next
  case (QueryStep X Y)
  with assms have [register]: \<open>compatible X Y\<close> by simp
  have \<open>norm ((X;Y) (function_oracle h) *\<^sub>V \<psi>) \<le> norm ((X;Y) (function_oracle h)) * norm \<psi>\<close>
    using norm_cblinfun by blast
  also have \<open>\<dots> = norm \<psi>\<close>
    by (simp add: register_norm)
  finally show ?thesis by (simp add: QueryStep)
qed

lemma norm_exec_program_le:
  assumes \<open>valid_program p\<close>
  shows \<open>norm (exec_program h p \<psi>) \<le> norm \<psi>\<close>
  using assms
proof (induction p arbitrary: \<psi>)
  case Nil
  then show ?case by simp
next
  case (Cons s p)
  then have \<open>norm (exec_program h p (exec_program_step h s \<psi>)) \<le> norm (exec_program_step h s \<psi>)\<close> by simp
  also have \<open>\<dots> \<le> norm \<psi>\<close>
  proof -
    have \<open>valid_program_step s\<close> using Cons.prems by simp
    then show ?thesis by (rule norm_exec_program_step_le)
  qed
  finally show ?case by simp
qed

lemma measurement_sum_le_one:
  fixes R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>register R\<close>
    and \<open>valid_program p\<close> and \<open>norm \<psi> \<le> 1\<close>
  shows \<open>(\<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) \<le> 1\<close>
proof -
  define \<phi> where \<open>\<phi> = exec_program h p \<psi>\<close>
  define n where \<open>n = norm (R (Proj (ket_invariant E)) *\<^sub>V \<phi>)\<close>
  have sum: \<open>(\<Sum>x\<in>E. measurement_probability R \<phi> x) = n\<^sup>2\<close>
    unfolding n_def by (rule measurement_probability_sum) simp_all
  have \<open>n \<le> norm \<phi>\<close>
    unfolding n_def by (rule is_Proj_reduces_norm, rule register_projector) simp_all
  moreover have \<open>norm \<phi> \<le> 1\<close>
    unfolding \<phi>_def using norm_exec_program_le[OF assms(2)] assms(3) by (rule order_trans)
  ultimately have n1: \<open>n \<le> 1\<close> by (rule order_trans)
  have n0: \<open>0 \<le> n\<close> unfolding n_def by (rule norm_ge_zero)
  have \<open>n\<^sup>2 \<le> 1\<close> using power_le_one[OF n0 n1] .
  then show ?thesis unfolding \<phi>_def[symmetric] using sum by simp
qed

subsection \<open>From square roots to an additive bound\<close>

lemma sqrt_bound_additive:
  fixes a b e :: real
  assumes \<open>sqrt a \<le> sqrt b + e\<close> and \<open>0 \<le> a\<close> \<open>a \<le> 1\<close> \<open>0 \<le> b\<close> \<open>b \<le> 1\<close> \<open>0 \<le> e\<close>
  shows \<open>a \<le> b + 3 * e\<close>
proof (cases \<open>e \<le> 1\<close>)
  case True
  have sb: \<open>sqrt b \<le> 1\<close> using assms(5) by simp
  have \<open>a = (sqrt a)\<^sup>2\<close> using assms(2) by simp
  also have \<open>\<dots> \<le> (sqrt b + e)\<^sup>2\<close>
    by (rule power_mono[OF assms(1)]) (simp add: assms(2))
  also have \<open>\<dots> = b + 2 * e * sqrt b + e\<^sup>2\<close>
    using assms(4) by (simp add: power2_sum)
  also have \<open>\<dots> \<le> b + 2 * e + e\<close>
  proof -
    have \<open>2 * e * sqrt b \<le> 2 * e\<close> using sb assms(6) by (simp add: mult_left_le)
    moreover have \<open>e\<^sup>2 \<le> e\<close> using True assms(6) by (simp add: power2_eq_square mult_left_le)
    ultimately show ?thesis by simp
  qed
  finally show ?thesis by simp
next
  case False
  then show ?thesis using assms(3) assms(4) by simp
qed

subsection \<open>The key term for all accounts, additive\<close>

theorem keyed_oracle_additive_accounts:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and realo mid :: \<open>('u::finite \<Rightarrow> 'k) \<Rightarrow> ('x \<Rightarrow> 'y::{finite,ab_group_add}) \<Rightarrow> ('x \<Rightarrow> 'y)\<close>
    and R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes vp: \<open>valid_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes [register]: \<open>register R\<close>
  assumes agree: \<open>\<And>\<kappa> h x. x \<notin> (\<Union>u. S (\<kappa> u)) \<Longrightarrow> mid \<kappa> h x = h x\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  assumes relabel: \<open>\<And>\<kappa>. \<exists>\<pi>. bij \<pi> \<and> (\<forall>h. realo \<kappa> (\<pi> h) = mid \<kappa> h)\<close>
  shows \<open>(\<Sum>\<kappa>\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo \<kappa> h) p \<psi>) x) / (CARD('u \<Rightarrow> 'k) * CARD('x \<Rightarrow> 'y))
       \<le> (\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y)
         + 6 * real (query_count p) * sqrt (CARD('u) / CARD('k))\<close>
proof -
  define a where \<open>a = (\<Sum>\<kappa>\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo \<kappa> h) p \<psi>) x) / (CARD('u \<Rightarrow> 'k) * CARD('x \<Rightarrow> 'y))\<close>
  define b where \<open>b = (\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y)\<close>
  define e where \<open>e = 2 * real (query_count p) * sqrt (CARD('u) / CARD('k))\<close>
  have sq: \<open>sqrt a \<le> sqrt b + e\<close>
    unfolding a_def b_def e_def by (rule keyed_oracle_sqrt_accounts[OF vp n1 assms(3) agree disj relabel])
  have le1: \<open>(\<Sum>x\<in>E. measurement_probability R (exec_program g p \<psi>) x) \<le> 1\<close> for g
    by (rule measurement_sum_le_one) (simp_all add: vp n1)
  have ge0: \<open>0 \<le> (\<Sum>x\<in>E. measurement_probability R (exec_program g p \<psi>) x)\<close> for g
    by (simp add: sum_nonneg measurement_probability_nonneg)
  have b01: \<open>0 \<le> b\<close> \<open>b \<le> 1\<close>
  proof -
    have \<open>(\<Sum>h\<in>(UNIV :: ('x \<Rightarrow> 'y) set). \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x)
        \<le> (\<Sum>h\<in>(UNIV :: ('x \<Rightarrow> 'y) set). 1)\<close>
      by (rule sum_mono) (rule le1)
    then have \<open>(\<Sum>h\<in>(UNIV :: ('x \<Rightarrow> 'y) set). \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) \<le> real CARD('x \<Rightarrow> 'y)\<close>
      by simp
    then show \<open>b \<le> 1\<close> unfolding b_def by (simp add: divide_le_eq)
    show \<open>0 \<le> b\<close> unfolding b_def by (simp add: sum_nonneg ge0)
  qed
  have a01: \<open>0 \<le> a\<close> \<open>a \<le> 1\<close>
  proof -
    have \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). \<Sum>h\<in>(UNIV :: ('x \<Rightarrow> 'y) set). \<Sum>x\<in>E. measurement_probability R (exec_program (realo \<kappa> h) p \<psi>) x)
        \<le> (\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). \<Sum>h\<in>(UNIV :: ('x \<Rightarrow> 'y) set). 1)\<close>
      by (intro sum_mono le1)
    then have \<open>(\<Sum>\<kappa>\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo \<kappa> h) p \<psi>) x)
        \<le> real CARD('u \<Rightarrow> 'k) * real CARD('x \<Rightarrow> 'y)\<close> by simp
    then show \<open>a \<le> 1\<close> unfolding a_def by (simp add: divide_le_eq)
    show \<open>0 \<le> a\<close> unfolding a_def by (simp add: sum_nonneg ge0)
  qed
  have \<open>0 \<le> e\<close> unfolding e_def by simp
  then have \<open>a \<le> b + 3 * e\<close> using sqrt_bound_additive sq a01 b01 by blast
  then show ?thesis unfolding a_def b_def e_def by simp
qed

end
