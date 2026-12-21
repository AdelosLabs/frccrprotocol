theory Key_Hybrid
  imports FRCCR_QROM.Stopped_Target
begin

text \<open>Keyed hash as a PRF, by a hybrid argument in the standard-oracle model. Two oracles that agree outside a set
  \<open>S\<close> give runs whose distance is at most twice the weight the queries put on \<open>S\<close>. When the sets \<open>S k\<close> for
  different keys are disjoint and the reference run does not depend on the key, these weights add to at most one per
  query, so on average over the key the two runs are close.\<close>

lemma oracle_diff_on:
  fixes h1 h2 :: \<open>'x \<Rightarrow> 'y::ab_group_add\<close>
  assumes \<open>\<And>x. x \<notin> S \<Longrightarrow> h1 x = h2 x\<close>
  shows \<open>function_oracle h1 - function_oracle h2 = (function_oracle h1 - function_oracle h2) o\<^sub>C\<^sub>L Fst (Proj (ket_invariant S))\<close>
proof (rule equal_ket)
  fix xy :: \<open>'x \<times> 'y\<close>
  obtain x y where xy: \<open>xy = (x,y)\<close>
    by force
  show \<open>(function_oracle h1 - function_oracle h2) *\<^sub>V ket xy
      = ((function_oracle h1 - function_oracle h2) o\<^sub>C\<^sub>L Fst (Proj (ket_invariant S))) *\<^sub>V ket xy\<close>
    by (cases \<open>x \<in> S\<close>)
      (auto simp: xy function_oracle_apply Fst_def tensor_op_ket Proj_ket_invariant_ket assms
        cblinfun.diff_left tensor_ell2_ket)
qed

lemma query_step_diff:
  assumes [register]: \<open>compatible X Y\<close>
  assumes agree: \<open>\<And>x. x \<notin> S \<Longrightarrow> h1 x = h2 x\<close>
  shows \<open>norm ((X;Y) (function_oracle h1) *\<^sub>V v - (X;Y) (function_oracle h2) *\<^sub>V v) \<le> 2 * norm (X (Proj (ket_invariant S)) *\<^sub>V v)\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  define D where \<open>D = function_oracle h1 - function_oracle h2\<close>
  define w where \<open>w = X (Proj (ket_invariant S)) *\<^sub>V v\<close>
  have DF: \<open>D = D o\<^sub>C\<^sub>L Fst (Proj (ket_invariant S))\<close>
    unfolding D_def by (rule oracle_diff_on) (rule agree)
  have \<open>(X;Y) (function_oracle h1) *\<^sub>V v - (X;Y) (function_oracle h2) *\<^sub>V v = (X;Y) D *\<^sub>V v\<close>
    by (simp add: D_def register_minus cblinfun.diff_left)
  also have \<open>(X;Y) D = (X;Y) D o\<^sub>C\<^sub>L (X;Y) (Fst (Proj (ket_invariant S)))\<close>
    by (subst DF) (simp add: register_mult)
  also have \<open>(X;Y) (Fst (Proj (ket_invariant S))) = X (Proj (ket_invariant S))\<close>
    using register_pair_Fst[of X Y] by (metis assms(1) comp_apply)
  finally have eq: \<open>(X;Y) (function_oracle h1) *\<^sub>V v - (X;Y) (function_oracle h2) *\<^sub>V v
      = (X;Y) (function_oracle h1) *\<^sub>V w - (X;Y) (function_oracle h2) *\<^sub>V w\<close>
    by (simp add: w_def D_def register_minus cblinfun.diff_left)
  have iso: \<open>isometry ((X;Y) (function_oracle h))\<close> for h
    by (simp add: register_unitary unitary_isometry)
  have \<open>norm ((X;Y) (function_oracle h1) *\<^sub>V w - (X;Y) (function_oracle h2) *\<^sub>V w)
      \<le> norm ((X;Y) (function_oracle h1) *\<^sub>V w) + norm ((X;Y) (function_oracle h2) *\<^sub>V w)\<close>
    by (rule norm_triangle_ineq4)
  also have \<open>\<dots> = 2 * norm w\<close>
    by (simp add: isometry_preserves_norm iso)
  finally show ?thesis
    using eq by (simp add: w_def)
qed

fun step_weight :: \<open>'x set \<Rightarrow> ('mem,'x,'y::ab_group_add) program_step \<Rightarrow> 'mem ell2 \<Rightarrow> real\<close> where
  \<open>step_weight S (QueryStep X Y) v = norm (X (Proj (ket_invariant S)) *\<^sub>V v)\<close>
| \<open>step_weight S (ProgramStep U) v = 0\<close>

lemma step_weight_nonquery: \<open>\<not> is_QueryStep s \<Longrightarrow> step_weight S s v = 0\<close>
  by (cases s) auto

fun contractive_step :: \<open>('mem,'x,'y::ab_group_add) program_step \<Rightarrow> bool\<close> where
  \<open>contractive_step (ProgramStep U) \<longleftrightarrow> norm U \<le> 1\<close>
| \<open>contractive_step (QueryStep X Y) \<longleftrightarrow> compatible X Y\<close>

definition contractive_program :: \<open>('mem,'x,'y::ab_group_add) program \<Rightarrow> bool\<close> where
  \<open>contractive_program p = list_all contractive_step p\<close>

lemma contractive_program_Nil[simp]: \<open>contractive_program []\<close>
  by (simp add: contractive_program_def)

lemma contractive_program_Cons[simp]: \<open>contractive_program (s # p) \<longleftrightarrow> contractive_step s \<and> contractive_program p\<close>
  by (simp add: contractive_program_def)

lemma valid_contractive_step: \<open>valid_program_step s \<Longrightarrow> contractive_step s\<close>
proof (cases s)
  case (ProgramStep U)
  assume \<open>valid_program_step s\<close>
  with ProgramStep have \<open>isometry U\<close>
    by simp
  then have \<open>norm U \<le> 1\<close>
    by (intro norm_cblinfun_bound) (simp_all add: isometry_preserves_norm)
  with ProgramStep show ?thesis
    by simp
qed simp

lemma valid_contractive: \<open>valid_program p \<Longrightarrow> contractive_program p\<close>
  by (simp add: valid_program_def contractive_program_def list_all_iff valid_contractive_step)

lemma contractive_program_append: \<open>contractive_program (p @ q) \<longleftrightarrow> contractive_program p \<and> contractive_program q\<close>
  by (simp add: contractive_program_def)

lemma norm_exec_step_diff:
  assumes \<open>contractive_step s\<close>
  shows \<open>norm (exec_program_step h s a - exec_program_step h s b) \<le> norm (a - b)\<close>
proof (cases s)
  case (ProgramStep U)
  with assms have nU: \<open>norm U \<le> 1\<close>
    by simp
  have \<open>norm (U *\<^sub>V a - U *\<^sub>V b) = norm (U *\<^sub>V (a - b))\<close>
    by (simp add: cblinfun.diff_right)
  also have \<open>\<dots> \<le> norm U * norm (a - b)\<close>
    by (rule norm_cblinfun)
  also have \<open>\<dots> \<le> 1 * norm (a - b)\<close>
    using nU by (intro mult_right_mono) auto
  finally show ?thesis
    using ProgramStep by simp
next
  case (QueryStep X Y)
  with assms have [register]: \<open>compatible X Y\<close>
    by simp
  have \<open>isometry ((X;Y) (function_oracle h))\<close>
    by (simp add: register_unitary unitary_isometry)
  then show ?thesis
    using QueryStep by (simp add: isometry_preserves_norm flip: cblinfun.diff_right)
qed

lemma norm_exec_program_le:
  assumes \<open>contractive_program p\<close>
  shows \<open>norm (exec_program h p \<psi>) \<le> norm \<psi>\<close>
  using assms
proof (induction p arbitrary: \<psi>)
  case Nil
  then show ?case
    by simp
next
  case (Cons s p)
  have \<open>norm (exec_program_step h s \<psi>) \<le> norm \<psi>\<close>
    using norm_exec_step_diff[of s h \<psi> 0] Cons.prems by (cases s) simp_all
  then show ?case
    using Cons.IH[of \<open>exec_program_step h s \<psi>\<close>] Cons.prems by (auto intro: order_trans)
qed

lemma step_diff_oracles:
  assumes \<open>contractive_step s\<close>
  assumes \<open>\<And>x. x \<notin> S \<Longrightarrow> h1 x = h2 x\<close>
  shows \<open>norm (exec_program_step h1 s v - exec_program_step h2 s v) \<le> 2 * step_weight S s v\<close>
proof (cases s)
  case (ProgramStep U)
  then show ?thesis
    by simp
next
  case (QueryStep X Y)
  with assms(1) have \<open>compatible X Y\<close>
    by simp
  then show ?thesis
    using QueryStep query_step_diff[OF _ assms(2)] by simp
qed

lemma exec_hybrid:
  assumes \<open>contractive_program p\<close>
  assumes agree: \<open>\<And>x. x \<notin> S \<Longrightarrow> h1 x = h2 x\<close>
  shows \<open>norm (exec_program h1 p \<psi> - exec_program h2 p \<psi>)
      \<le> 2 * (\<Sum>j<length p. step_weight S (p!j) (exec_program h2 (take j p) \<psi>))\<close>
  using assms(1)
proof (induction p rule: rev_induct)
  case Nil
  then show ?case
    by simp
next
  case (snoc s p)
  then have vp: \<open>contractive_program p\<close> and vs: \<open>contractive_step s\<close>
    by (simp_all add: contractive_program_append)
  define e1 e2 where \<open>e1 = exec_program h1 p \<psi>\<close> and \<open>e2 = exec_program h2 p \<psi>\<close>
  have ex: \<open>exec_program h (p @ [s]) \<psi> = exec_program_step h s (exec_program h p \<psi>)\<close> for h
    by (simp add: exec_program_append)
  have \<open>norm (exec_program_step h1 s e1 - exec_program_step h2 s e2)
      \<le> norm (exec_program_step h1 s e1 - exec_program_step h1 s e2) + norm (exec_program_step h1 s e2 - exec_program_step h2 s e2)\<close>
    using norm_triangle_ineq[of \<open>exec_program_step h1 s e1 - exec_program_step h1 s e2\<close> \<open>exec_program_step h1 s e2 - exec_program_step h2 s e2\<close>]
    by simp
  also have \<open>\<dots> \<le> norm (e1 - e2) + 2 * step_weight S s e2\<close>
    by (intro add_mono norm_exec_step_diff step_diff_oracles vs agree)
  also have \<open>\<dots> \<le> 2 * (\<Sum>j<length p. step_weight S (p!j) (exec_program h2 (take j p) \<psi>)) + 2 * step_weight S s e2\<close>
    using snoc.IH vp by (simp add: e1_def e2_def)
  also have \<open>\<dots> = 2 * (\<Sum>j<length (p @ [s]). step_weight S ((p @ [s])!j) (exec_program h2 (take j (p @ [s])) \<psi>))\<close>
  proof -
    have \<open>(\<Sum>j<length p. step_weight S ((p @ [s])!j) (exec_program h2 (take j (p @ [s])) \<psi>))
        = (\<Sum>j<length p. step_weight S (p!j) (exec_program h2 (take j p) \<psi>))\<close>
      by (rule sum.cong) (auto simp: nth_append)
    then show ?thesis
      by (simp add: e2_def distrib_left)
  qed
  finally show ?case
    by (simp add: ex e1_def e2_def)
qed

lemma card_query_steps:
  \<open>card {j. j < length p \<and> is_QueryStep (p!j)} = query_count p\<close>
proof -
  have \<open>real (card {j. j < length p \<and> is_QueryStep (p!j)}) = (\<Sum>j<length p. if is_QueryStep (p!j) then 1 else 0 :: real)\<close>
    by (simp add: sum.If_cases lessThan_def Int_def conj_commute)
  then show ?thesis
    by (simp add: query_count_as_sum)
qed

lemma weights_sum_le_one:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
  assumes [register]: \<open>register X\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  shows \<open>(\<Sum>k\<in>UNIV. (norm (X (Proj (ket_invariant (S k))) *\<^sub>V e))\<^sup>2) \<le> (norm e)\<^sup>2\<close>
proof -
  have \<open>(\<Sum>k\<in>UNIV. (norm (X (Proj (ket_invariant (S k))) *\<^sub>V e))\<^sup>2) = (\<Sum>k\<in>UNIV. \<Sum>x\<in>S k. measurement_probability X e x)\<close>
    by (simp add: measurement_probability_sum)
  also have \<open>\<dots> = (\<Sum>x\<in>(\<Union>k. S k). measurement_probability X e x)\<close>
    by (rule sum.UNION_disjoint[symmetric]) (use disj in auto)
  also have \<open>\<dots> \<le> (\<Sum>x\<in>UNIV. measurement_probability X e x)\<close>
    by (rule sum_mono2) (auto simp: measurement_probability_def)
  also have \<open>\<dots> = (norm e)\<^sup>2\<close>
    by (simp add: measurement_probability_sum)
  finally show ?thesis .
qed

theorem key_hybrid:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and h :: \<open>'x \<Rightarrow> 'y::ab_group_add\<close>
    and mid :: \<open>'k \<Rightarrow> 'x \<Rightarrow> 'y\<close>
  assumes vp: \<open>contractive_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes agree: \<open>\<And>k x. x \<notin> S k \<Longrightarrow> mid k x = h x\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  shows \<open>(\<Sum>k\<in>UNIV. (norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>))\<^sup>2) \<le> 4 * (real (query_count p))\<^sup>2\<close>
proof -
  define e where \<open>e j = exec_program h (take j p) \<psi>\<close> for j
  define A where \<open>A = {j. j < length p \<and> is_QueryStep (p!j)}\<close>
  define w where \<open>w k j = step_weight (S k) (p!j) (e j)\<close> for k j
  have finA: \<open>finite A\<close>
    by (simp add: A_def)
  have cardA: \<open>card A = query_count p\<close>
    by (simp add: A_def card_query_steps)
  have w_nonneg: \<open>w k j \<ge> 0\<close> for k j
    by (cases \<open>p!j\<close>) (simp_all add: w_def)
  have sumA: \<open>(\<Sum>j<length p. w k j) = (\<Sum>j\<in>A. w k j)\<close> for k
  proof -
    have \<open>(\<Sum>j<length p. w k j) = (\<Sum>j\<in>{..<length p} \<inter> {j. is_QueryStep (p!j)}. w k j)\<close>
      by (rule sum.mono_neutral_right) (auto simp: w_def step_weight_nonquery)
    also have \<open>{..<length p} \<inter> {j. is_QueryStep (p!j)} = A\<close>
      by (auto simp: A_def)
    finally show ?thesis .
  qed
  have dist_k: \<open>norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>) \<le> 2 * (\<Sum>j\<in>A. w k j)\<close> for k
  proof -
    have \<open>norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>) \<le> 2 * (\<Sum>j<length p. w k j)\<close>
      unfolding w_def e_def by (rule exec_hybrid[OF vp]) (rule agree)
    then show ?thesis
      by (simp only: sumA)
  qed
  have sq_k: \<open>(norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>))\<^sup>2 \<le> 4 * real (query_count p) * (\<Sum>j\<in>A. (w k j)\<^sup>2)\<close> for k
  proof -
    have \<open>(norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>))\<^sup>2 \<le> (2 * (\<Sum>j\<in>A. w k j))\<^sup>2\<close>
      using dist_k[of k] by (intro power_mono) auto
    also have \<open>\<dots> = 4 * (\<Sum>j\<in>A. w k j)\<^sup>2\<close>
      by (simp add: power_mult_distrib)
    also have \<open>\<dots> \<le> 4 * ((\<Sum>j\<in>A. (w k j)\<^sup>2) * card A)\<close>
      using sum_squared_le_sum_of_squares[of \<open>w k\<close> A] by simp
    finally show ?thesis
      by (simp add: cardA algebra_simps)
  qed
  have per_j: \<open>(\<Sum>k\<in>UNIV. (w k j)\<^sup>2) \<le> 1\<close> if \<open>j \<in> A\<close> for j
  proof -
    from that obtain X Y where step: \<open>p!j = QueryStep X Y\<close>
      by (auto simp: A_def elim: is_QueryStep.cases)
    have \<open>contractive_step (p!j)\<close>
      using vp that by (auto simp: A_def contractive_program_def list_all_length)
    with step have [register]: \<open>register X\<close>
      using compatible_register1 by auto
    have ne: \<open>norm (e j) \<le> 1\<close>
    proof -
      have \<open>contractive_program (take j p)\<close>
        using vp by (auto simp: contractive_program_def list_all_iff dest: in_set_takeD)
      then have \<open>norm (exec_program h (take j p) \<psi>) \<le> norm \<psi>\<close>
        by (rule norm_exec_program_le)
      then show ?thesis
        unfolding e_def using n1 by linarith
    qed
    have \<open>(\<Sum>k\<in>UNIV. (w k j)\<^sup>2) \<le> (norm (e j))\<^sup>2\<close>
      using weights_sum_le_one[of X S \<open>e j\<close>] disj by (simp add: w_def step)
    also have \<open>\<dots> \<le> 1\<close>
      using ne by (simp add: power_le_one)
    finally show ?thesis .
  qed
  have \<open>(\<Sum>k\<in>UNIV. (norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>))\<^sup>2)
      \<le> (\<Sum>k\<in>UNIV. 4 * real (query_count p) * (\<Sum>j\<in>A. (w k j)\<^sup>2))\<close>
    by (rule sum_mono) (rule sq_k)
  also have \<open>\<dots> = 4 * real (query_count p) * (\<Sum>j\<in>A. \<Sum>k\<in>UNIV. (w k j)\<^sup>2)\<close>
    by (simp add: sum_distrib_left sum.swap[of _ UNIV A])
  also have \<open>\<dots> \<le> 4 * real (query_count p) * (\<Sum>j\<in>A. 1)\<close>
    by (intro mult_left_mono sum_mono per_j) auto
  also have \<open>\<dots> = 4 * (real (query_count p))\<^sup>2\<close>
    by (simp add: cardA power2_eq_square)
  finally show ?thesis .
qed

lemma event_prob_diff:
  fixes R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>register R\<close>
  assumes na: \<open>norm a \<le> 1\<close> and nb: \<open>norm b \<le> 1\<close>
  shows \<open>\<bar>(\<Sum>x\<in>E. measurement_probability R a x) - (\<Sum>x\<in>E. measurement_probability R b x)\<bar> \<le> 2 * norm (a - b)\<close>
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
  define A B where \<open>A = norm (P *\<^sub>V a)\<close> and \<open>B = norm (P *\<^sub>V b)\<close>
  have pa: \<open>(\<Sum>x\<in>E. measurement_probability R a x) = A\<^sup>2\<close> and pb: \<open>(\<Sum>x\<in>E. measurement_probability R b x) = B\<^sup>2\<close>
    by (simp_all add: A_def B_def P_def measurement_probability_sum)
  have A1: \<open>A \<le> 1\<close> and B1: \<open>B \<le> 1\<close>
    using nP[of a] nP[of b] na nb by (simp_all add: A_def B_def)
  have A0: \<open>A \<ge> 0\<close> and B0: \<open>B \<ge> 0\<close>
    by (simp_all add: A_def B_def)
  have dAB: \<open>\<bar>A - B\<bar> \<le> norm (a - b)\<close>
  proof -
    have \<open>\<bar>A - B\<bar> \<le> norm (P *\<^sub>V a - P *\<^sub>V b)\<close>
      unfolding A_def B_def by (rule norm_triangle_ineq3)
    also have \<open>\<dots> = norm (P *\<^sub>V (a - b))\<close>
      by (simp add: cblinfun.diff_right)
    also have \<open>\<dots> \<le> norm (a - b)\<close>
      by (rule nP)
    finally show ?thesis .
  qed
  have \<open>A\<^sup>2 - B\<^sup>2 = (A - B) * (A + B)\<close>
    by (simp add: power2_eq_square algebra_simps)
  then have \<open>\<bar>A\<^sup>2 - B\<^sup>2\<bar> = \<bar>A - B\<bar> * (A + B)\<close>
    using A0 B0 by (simp add: abs_mult)
  also have \<open>\<dots> \<le> norm (a - b) * 2\<close>
    using dAB A1 B1 A0 B0 by (intro mult_mono) auto
  finally show ?thesis
    by (simp add: pa pb mult.commute)
qed

theorem keyed_oracle_indistinguishable:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and realo mid :: \<open>'k \<Rightarrow> ('x \<Rightarrow> 'y::{finite,ab_group_add}) \<Rightarrow> ('x \<Rightarrow> 'y)\<close>
    and R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes vp: \<open>valid_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes [register]: \<open>register R\<close>
  assumes agree: \<open>\<And>k h x. x \<notin> S k \<Longrightarrow> mid k h x = h x\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  assumes relabel: \<open>\<And>k. \<exists>\<pi>. bij \<pi> \<and> (\<forall>h. realo k (\<pi> h) = mid k h)\<close>
  shows \<open>\<bar>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo k h) p \<psi>) x) / (CARD('k) * CARD('x \<Rightarrow> 'y))
        - (\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y)\<bar>
       \<le> 4 * real (query_count p) / sqrt CARD('k)\<close>
proof -
  define F where \<open>F g = (\<Sum>x\<in>E. measurement_probability R (exec_program g p \<psi>) x)\<close> for g
  define d where \<open>d k h = norm (exec_program (mid k h) p \<psi> - exec_program h p \<psi>)\<close> for k h
  define K :: real where \<open>K = CARD('k)\<close>
  define M :: real where \<open>M = CARD('x \<Rightarrow> 'y)\<close>
  define q :: real where \<open>q = real (query_count p)\<close>
  have K0: \<open>K > 0\<close> and M0: \<open>M > 0\<close> and q0: \<open>q \<ge> 0\<close>
    by (simp_all add: K_def M_def q_def)
  have re: \<open>(\<Sum>h\<in>UNIV. F (realo k h)) = (\<Sum>h\<in>UNIV. F (mid k h))\<close> for k
  proof -
    obtain \<pi> where \<pi>: \<open>bij \<pi>\<close> \<open>\<And>h. realo k (\<pi> h) = mid k h\<close>
      using relabel by blast
    have \<open>(\<Sum>h\<in>UNIV. F (mid k h)) = (\<Sum>h\<in>UNIV. F (realo k (\<pi> h)))\<close>
      by (simp add: \<pi>(2))
    also have \<open>\<dots> = (\<Sum>h\<in>UNIV. F (realo k h))\<close>
      by (rule sum.reindex_bij_betw) (use \<pi>(1) in \<open>simp add: bij_betw_def bij_def\<close>)
    finally show ?thesis
      by simp
  qed
  have vc: \<open>contractive_program p\<close>
    using vp by (rule valid_contractive)
  have norms: \<open>norm (exec_program g p \<psi>) \<le> 1\<close> for g
    using norm_exec_program_le[OF vc, of g \<psi>] n1 by simp
  have step: \<open>\<bar>F (mid k h) - F h\<bar> \<le> 2 * d k h\<close> for k h
    unfolding F_def d_def by (rule event_prob_diff) (simp_all add: norms)
  have sum_d: \<open>(\<Sum>k\<in>UNIV. d k h) \<le> 2 * q * sqrt K\<close> for h
  proof -
    have hk: \<open>(\<Sum>k\<in>UNIV. (d k h)\<^sup>2) \<le> 4 * q\<^sup>2\<close>
      unfolding d_def q_def by (rule key_hybrid[OF vc n1, where S=S and mid=\<open>\<lambda>k. mid k h\<close> and h=h]) (simp_all add: agree disj)
    have \<open>(\<Sum>k\<in>UNIV. d k h)\<^sup>2 \<le> (\<Sum>k\<in>UNIV. (d k h)\<^sup>2) * K\<close>
      using sum_squared_le_sum_of_squares[of \<open>\<lambda>k. d k h\<close> UNIV] by (simp add: K_def)
    also have \<open>\<dots> \<le> 4 * q\<^sup>2 * K\<close>
      using hk K0 by (intro mult_right_mono) auto
    also have \<open>\<dots> = (2 * q * sqrt K)\<^sup>2\<close>
      using K0 by (simp add: power_mult_distrib)
    finally have sq: \<open>(\<Sum>k\<in>UNIV. d k h)\<^sup>2 \<le> (2 * q * sqrt K)\<^sup>2\<close> .
    have \<open>0 \<le> 2 * q * sqrt K\<close>
      using q0 K0 by simp
    with sq show ?thesis
      by (rule power2_le_imp_le)
  qed
  have \<open>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) - K * (\<Sum>h\<in>UNIV. F h) = (\<Sum>h\<in>UNIV. \<Sum>k\<in>UNIV. F (mid k h) - F h)\<close>
  proof -
    have \<open>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) = (\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (mid k h))\<close>
      by (rule sum.cong[OF refl re])
    also have \<open>\<dots> = (\<Sum>h\<in>UNIV. \<Sum>k\<in>UNIV. F (mid k h))\<close>
      by (rule sum.swap)
    finally show ?thesis
      by (simp add: sum_subtractf sum_distrib_left K_def)
  qed
  then have \<open>\<bar>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) - K * (\<Sum>h\<in>UNIV. F h)\<bar> \<le> (\<Sum>h\<in>UNIV. \<Sum>k\<in>UNIV. 2 * d k h)\<close>
    by (simp only:) (intro order_trans[OF sum_abs] sum_mono order_trans[OF sum_abs] step)
  also have \<open>\<dots> \<le> (\<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). 4 * q * sqrt K)\<close>
  proof (rule sum_mono)
    fix h :: \<open>'x \<Rightarrow> 'y\<close>
    have \<open>(\<Sum>k\<in>UNIV. 2 * d k h) = 2 * (\<Sum>k\<in>UNIV. d k h)\<close>
      by (simp add: sum_distrib_left)
    also have \<open>\<dots> \<le> 2 * (2 * q * sqrt K)\<close>
      using sum_d[of h] by simp
    finally show \<open>(\<Sum>k\<in>UNIV. 2 * d k h) \<le> 4 * q * sqrt K\<close>
      by simp
  qed
  also have \<open>\<dots> = M * (4 * q * sqrt K)\<close>
    by (simp add: M_def)
  finally have main: \<open>\<bar>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) - K * (\<Sum>h\<in>UNIV. F h)\<bar> \<le> M * (4 * q * sqrt K)\<close> .
  have lhs: \<open>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) / (K * M) - (\<Sum>h\<in>UNIV. F h) / M
      = ((\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) - K * (\<Sum>h\<in>UNIV. F h)) / (K * M)\<close>
    using K0 M0 by (simp add: field_simps)
  have \<open>\<bar>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) / (K * M) - (\<Sum>h\<in>UNIV. F h) / M\<bar>
      = \<bar>(\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) - K * (\<Sum>h\<in>UNIV. F h)\<bar> / (K * M)\<close>
    unfolding lhs using K0 M0 by (simp add: abs_divide)
  also have \<open>\<dots> \<le> M * (4 * q * sqrt K) / (K * M)\<close>
    using main K0 M0 by (intro divide_right_mono) auto
  also have \<open>\<dots> = 4 * q * sqrt K / K\<close>
    using M0 by simp
  also have \<open>\<dots> = 4 * q / sqrt K\<close>
    using K0 by (simp add: field_simps)
  finally show ?thesis
    by (simp add: F_def K_def M_def q_def)
qed

end
