theory Exposure
  imports Key_Hybrid
begin

text \<open>Exposure before the cut (Lie and Marsh, Lemma 2, equality part). The secret is routed through an equality
  oracle \<open>E s\<close>, which is nonzero only at the planted secret \<open>s\<close>. If the bad projector kills the run in which the
  equality oracle is replaced by the zero oracle (every database entry then comes from an honest request), then the
  bad norm at the cut, squared and summed over all secrets, is at most \<open>4T\<^sup>2\<close>, where \<open>T\<close> counts the equality calls.
  Averaged over a uniform secret this is \<open>4T\<^sup>2/2\<^sup>\<lambda>\<close>.\<close>

theorem exposure_equality:
  fixes E :: \<open>'s::finite \<Rightarrow> 's \<Rightarrow> 'y::ab_group_add\<close>
    and Pi :: \<open>'mem ell2 \<Rightarrow>\<^sub>C\<^sub>L 'mem ell2\<close>
  assumes vp: \<open>contractive_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes nPi: \<open>norm Pi \<le> 1\<close>
  assumes planted: \<open>\<And>s x. x \<noteq> s \<Longrightarrow> E s x = 0\<close>
  assumes kill: \<open>Pi *\<^sub>V exec_program (\<lambda>_. 0) p \<psi> = 0\<close>
  shows \<open>(\<Sum>s\<in>UNIV. (norm (Pi *\<^sub>V exec_program (E s) p \<psi>))\<^sup>2) \<le> 4 * (real (query_count p))\<^sup>2\<close>
proof -
  define e0 where \<open>e0 = exec_program (\<lambda>_. 0 :: 'y) p \<psi>\<close>
  have one: \<open>norm (Pi *\<^sub>V exec_program (E s) p \<psi>) \<le> norm (exec_program (E s) p \<psi> - e0)\<close> for s
  proof -
    have \<open>Pi *\<^sub>V exec_program (E s) p \<psi> = Pi *\<^sub>V (exec_program (E s) p \<psi> - e0)\<close>
      using kill by (simp add: e0_def cblinfun.diff_right)
    also have \<open>norm \<dots> \<le> norm Pi * norm (exec_program (E s) p \<psi> - e0)\<close>
      by (rule norm_cblinfun)
    also have \<open>\<dots> \<le> 1 * norm (exec_program (E s) p \<psi> - e0)\<close>
      using nPi by (intro mult_right_mono) auto
    finally show ?thesis
      by simp
  qed
  have \<open>(\<Sum>s\<in>UNIV. (norm (Pi *\<^sub>V exec_program (E s) p \<psi>))\<^sup>2) \<le> (\<Sum>s\<in>UNIV. (norm (exec_program (E s) p \<psi> - e0))\<^sup>2)\<close>
    by (intro sum_mono power_mono one) simp
  also have \<open>\<dots> \<le> 4 * (real (query_count p))\<^sup>2\<close>
    unfolding e0_def
    by (rule key_hybrid[OF vp n1, where S=\<open>\<lambda>s. {s}\<close> and mid=E and h=\<open>\<lambda>_. 0\<close>]) (simp_all add: planted)
  finally show ?thesis .
qed

corollary exposure_equality_avg:
  fixes E :: \<open>'s::finite \<Rightarrow> 's \<Rightarrow> 'y::ab_group_add\<close>
    and Pi :: \<open>'mem ell2 \<Rightarrow>\<^sub>C\<^sub>L 'mem ell2\<close>
  assumes \<open>contractive_program p\<close> \<open>norm \<psi> \<le> 1\<close> \<open>norm Pi \<le> 1\<close>
  assumes \<open>\<And>s x. x \<noteq> s \<Longrightarrow> E s x = 0\<close>
  assumes \<open>Pi *\<^sub>V exec_program (\<lambda>_. 0) p \<psi> = 0\<close>
  shows \<open>(\<Sum>s\<in>UNIV. (norm (Pi *\<^sub>V exec_program (E s) p \<psi>))\<^sup>2) / CARD('s) \<le> 4 * (real (query_count p))\<^sup>2 / CARD('s)\<close>
  using exposure_equality[OF assms] by (simp add: divide_right_mono)

lemma hybrid_weight_bound:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and h :: \<open>'x \<Rightarrow> 'y::ab_group_add\<close>
  assumes vp: \<open>contractive_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  shows \<open>(\<Sum>k\<in>UNIV. (2 * (\<Sum>j<length p. step_weight (S k) (p!j) (exec_program h (take j p) \<psi>)))\<^sup>2) \<le> 4 * (real (query_count p))\<^sup>2\<close>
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
  have sq_k: \<open>(2 * (\<Sum>j<length p. step_weight (S k) (p!j) (exec_program h (take j p) \<psi>)))\<^sup>2 \<le> 4 * real (query_count p) * (\<Sum>j\<in>A. (w k j)\<^sup>2)\<close> for k
  proof -
    have \<open>(2 * (\<Sum>j<length p. step_weight (S k) (p!j) (exec_program h (take j p) \<psi>)))\<^sup>2 = (2 * (\<Sum>j\<in>A. w k j))\<^sup>2\<close>
      using sumA[of k] by (simp add: w_def e_def)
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
  have \<open>(\<Sum>k\<in>UNIV. (2 * (\<Sum>j<length p. step_weight (S k) (p!j) (exec_program h (take j p) \<psi>)))\<^sup>2)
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


text \<open>The cut is chosen by the run. Branch \<open>t\<close> of a register \<open>T\<close> stops at step \<open>c t\<close>, and every step from then on
  commutes with that branch. The distances of the two runs, each taken in its branch at its own stopping step, add up
  in squares to at most the square of the plain hybrid bound.\<close>

lemma branch_norm_sum:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'm update\<close>
  assumes [register]: \<open>register T\<close>
  shows \<open>(\<Sum>t\<in>UNIV. (norm (T (selfbutter (ket t)) *\<^sub>V v))\<^sup>2) = (norm v)\<^sup>2\<close>
  using measurement_probability_sum[OF assms, where F=UNIV and \<psi>=v]
  by (simp add: measurement_probability_def register_of_id butterfly_eq_proj)

lemma branch_orth:
  fixes T :: \<open>'t update \<Rightarrow> 'm update\<close>
  assumes [register]: \<open>register T\<close>
  shows \<open>T (selfbutter (ket t)) o\<^sub>C\<^sub>L T (selfbutter (ket t')) = (if t = t' then T (selfbutter (ket t)) else 0)\<close>
proof (cases \<open>t = t'\<close>)
  case True
  then show ?thesis
    by (simp add: register_mult cinner_ket)
next
  case False
  then show ?thesis
    by (simp add: register_mult cinner_ket complex_vector.linear_0[OF clinear_register])
qed

definition step_op :: \<open>('x \<Rightarrow> 'y::ab_group_add) \<Rightarrow> ('mem,'x,'y) program_step \<Rightarrow> 'mem update\<close> where
  \<open>step_op h s = (case s of ProgramStep U \<Rightarrow> U | QueryStep X Y \<Rightarrow> (X;Y) (function_oracle h))\<close>

lemma exec_step_op: \<open>exec_program_step h s v = step_op h s *\<^sub>V v\<close>
  by (cases s) (simp_all add: step_op_def)

lemma step_op_keeps:
  assumes \<open>step_keeps T t s\<close>
  shows \<open>step_op h s o\<^sub>C\<^sub>L T (selfbutter (ket t)) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L step_op h s\<close>
proof (cases s)
  case (ProgramStep U)
  with assms show ?thesis
    by (simp add: step_op_def)
next
  case (QueryStep X Y)
  with assms have c: \<open>compatible (X;Y) T\<close>
    by simp
  show ?thesis
    using QueryStep swap_registers[OF c, of \<open>function_oracle h\<close> \<open>selfbutter (ket t)\<close>] by (simp add: step_op_def)
qed

lemma commute_sum:
  assumes \<open>\<And>t. t \<in> A \<Longrightarrow> U o\<^sub>C\<^sub>L P t = P t o\<^sub>C\<^sub>L U\<close>
  shows \<open>U o\<^sub>C\<^sub>L (id_cblinfun - (\<Sum>t\<in>A. P t)) = (id_cblinfun - (\<Sum>t\<in>A. P t)) o\<^sub>C\<^sub>L U\<close>
  using assms by (simp add: cblinfun_compose_minus_left cblinfun_compose_minus_right
      cblinfun_compose_sum_left cblinfun_compose_sum_right cong: sum.cong)

lemma sqrt_step:
  fixes A x y w :: real
  assumes \<open>A \<ge> 0\<close> \<open>x \<ge> 0\<close> \<open>w \<ge> 0\<close> \<open>y \<ge> 0\<close> \<open>y \<le> x + w\<close>
  shows \<open>sqrt (A + y\<^sup>2) \<le> sqrt (A + x\<^sup>2) + w\<close>
proof -
  have sx: \<open>x \<le> sqrt (A + x\<^sup>2)\<close>
    using assms by (simp add: real_le_rsqrt)
  have \<open>A + y\<^sup>2 \<le> A + (x + w)\<^sup>2\<close>
    using assms by (simp add: power_mono)
  also have \<open>\<dots> \<le> (sqrt (A + x\<^sup>2) + w)\<^sup>2\<close>
  proof -
    define s where \<open>s = sqrt (A + x\<^sup>2)\<close>
    have s2: \<open>s\<^sup>2 = A + x\<^sup>2\<close>
      using assms by (simp add: s_def)
    have xw: \<open>2 * x * w \<le> 2 * s * w\<close>
      using sx assms by (intro mult_right_mono) (simp_all add: s_def)
    have \<open>A + (x + w)\<^sup>2 = A + x\<^sup>2 + 2 * x * w + w\<^sup>2\<close>
      by (simp add: power2_sum)
    also have \<open>\<dots> \<le> s\<^sup>2 + 2 * s * w + w\<^sup>2\<close>
      using s2 xw by linarith
    also have \<open>\<dots> = (s + w)\<^sup>2\<close>
      by (simp add: power2_sum)
    finally show ?thesis
      by (simp add: s_def)
  qed
  finally show ?thesis
    using assms by (simp add: real_sqrt_le_iff real_le_lsqrt)
qed

theorem stopped_hybrid:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'm update\<close>
    and c :: \<open>'t \<Rightarrow> nat\<close>
    and h1 h2 :: \<open>'x \<Rightarrow> 'y::ab_group_add\<close>
  assumes [register]: \<open>register T\<close>
  assumes vp: \<open>contractive_program p\<close>
  assumes agree: \<open>\<And>x. x \<notin> S \<Longrightarrow> h1 x = h2 x\<close>
  assumes cle: \<open>\<And>t. c t \<le> length p\<close>
  assumes keeps: \<open>\<And>t j. c t \<le> j \<Longrightarrow> j < length p \<Longrightarrow> step_keeps T t (p!j)\<close>
  shows \<open>sqrt (\<Sum>t\<in>UNIV. (norm (T (selfbutter (ket t)) *\<^sub>V
            (exec_program h1 (take (c t) p) \<psi> - exec_program h2 (take (c t) p) \<psi>)))\<^sup>2)
       \<le> 2 * (\<Sum>j<length p. step_weight S (p!j) (exec_program h2 (take j p) \<psi>))\<close>
proof -
  define P where \<open>P t = T (selfbutter (ket t))\<close> for t
  define e1 e2 where \<open>e1 j = exec_program h1 (take j p) \<psi>\<close> and \<open>e2 j = exec_program h2 (take j p) \<psi>\<close> for j
  define \<delta> where \<open>\<delta> j = e1 j - e2 j\<close> for j
  define Q where \<open>Q n = id_cblinfun - (\<Sum>t\<in>{t. c t \<le> n}. P t)\<close> for n
  define w where \<open>w j = step_weight S (p!j) (e2 j)\<close> for j
  define Nsq where \<open>Nsq n = (\<Sum>t\<in>UNIV. if c t \<le> n then (norm (P t *\<^sub>V \<delta> (c t)))\<^sup>2 else (norm (P t *\<^sub>V \<delta> n))\<^sup>2)\<close> for n
  define Ast where \<open>Ast n = (\<Sum>t\<in>UNIV. if c t \<le> n then (norm (P t *\<^sub>V \<delta> (c t)))\<^sup>2 else 0)\<close> for n
  have PQ: \<open>P t *\<^sub>V (Q n *\<^sub>V v) = (if c t \<le> n then 0 else P t *\<^sub>V v)\<close> for t n v
  proof -
    have \<open>P t o\<^sub>C\<^sub>L (\<Sum>t'\<in>{t. c t \<le> n}. P t') = (\<Sum>t'\<in>{t. c t \<le> n}. if t = t' then P t else 0)\<close>
      by (simp add: cblinfun_compose_sum_right P_def branch_orth)
    also have \<open>\<dots> = (if c t \<le> n then P t else 0)\<close>
      by (simp add: sum.delta)
    finally have \<open>P t o\<^sub>C\<^sub>L Q n = (if c t \<le> n then 0 else P t)\<close>
      by (simp add: Q_def cblinfun_compose_minus_right)
    then show ?thesis
      by (metis cblinfun_apply_cblinfun_compose zero_cblinfun.rep_eq)
  qed
  have normQ: \<open>(norm (Q n *\<^sub>V v))\<^sup>2 = (\<Sum>t\<in>UNIV. if c t \<le> n then 0 else (norm (P t *\<^sub>V v))\<^sup>2)\<close> for n v
  proof -
    have \<open>(norm (Q n *\<^sub>V v))\<^sup>2 = (\<Sum>t\<in>UNIV. (norm (P t *\<^sub>V (Q n *\<^sub>V v)))\<^sup>2)\<close>
      unfolding P_def by (rule branch_norm_sum[symmetric]) simp
    also have \<open>\<dots> = (\<Sum>t\<in>UNIV. if c t \<le> n then 0 else (norm (P t *\<^sub>V v))\<^sup>2)\<close>
      by (rule sum.cong) (simp_all add: PQ)
    finally show ?thesis .
  qed
  have Q_le: \<open>norm (Q n *\<^sub>V v) \<le> norm v\<close> for n v
  proof -
    have \<open>(norm (Q n *\<^sub>V v))\<^sup>2 \<le> (\<Sum>t\<in>UNIV. (norm (P t *\<^sub>V v))\<^sup>2)\<close>
      unfolding normQ by (rule sum_mono) simp
    also have \<open>\<dots> = (norm v)\<^sup>2\<close>
      unfolding P_def by (rule branch_norm_sum) simp
    finally have \<open>(norm (Q n *\<^sub>V v))\<^sup>2 \<le> (norm v)\<^sup>2\<close> .
    then show ?thesis
      by (rule power2_le_imp_le) simp
  qed
  have split_if: \<open>(\<Sum>t\<in>UNIV. if c t \<le> n then a t else b t) = (\<Sum>t\<in>UNIV. if c t \<le> n then a t else 0) + (\<Sum>t\<in>UNIV. if c t \<le> n then 0 else b t)\<close>
    for n and a b :: \<open>'t \<Rightarrow> real\<close>
  proof -
    have \<open>(\<Sum>t\<in>UNIV. if c t \<le> n then a t else b t) = (\<Sum>t\<in>UNIV. (if c t \<le> n then a t else 0) + (if c t \<le> n then 0 else b t))\<close>
      by (rule sum.cong) simp_all
    also have \<open>\<dots> = (\<Sum>t\<in>UNIV. if c t \<le> n then a t else 0) + (\<Sum>t\<in>UNIV. if c t \<le> n then 0 else b t)\<close>
      by (rule sum.distrib)
    finally show ?thesis .
  qed
  have Nsq_split: \<open>Nsq n = Ast n + (norm (Q n *\<^sub>V \<delta> n))\<^sup>2\<close> for n
    unfolding Nsq_def Ast_def normQ by (rule split_if)
  have Nsq_Suc: \<open>Nsq (Suc n) = Ast n + (norm (Q n *\<^sub>V \<delta> (Suc n)))\<^sup>2\<close> for n
  proof -
    have \<open>Nsq (Suc n) = (\<Sum>t\<in>UNIV. if c t \<le> n then (norm (P t *\<^sub>V \<delta> (c t)))\<^sup>2 else (norm (P t *\<^sub>V \<delta> (Suc n)))\<^sup>2)\<close>
      unfolding Nsq_def by (rule sum.cong) (auto simp: le_Suc_eq)
    also have \<open>\<dots> = Ast n + (norm (Q n *\<^sub>V \<delta> (Suc n)))\<^sup>2\<close>
      unfolding Ast_def normQ by (rule split_if)
    finally show ?thesis .
  qed
  have Ast0: \<open>Ast n \<ge> 0\<close> for n
    unfolding Ast_def by (rule sum_nonneg) simp
  have w0: \<open>w j \<ge> 0\<close> for j
    by (cases \<open>p!j\<close>) (simp_all add: w_def)
  have commQ: \<open>step_op h (p!n) o\<^sub>C\<^sub>L Q n = Q n o\<^sub>C\<^sub>L step_op h (p!n)\<close> if \<open>n < length p\<close> for h n
    unfolding Q_def P_def
  proof (rule commute_sum)
    fix t
    assume \<open>t \<in> {t. c t \<le> n}\<close>
    then have \<open>step_keeps T t (p!n)\<close>
      using keeps that by simp
    then show \<open>step_op h (p!n) o\<^sub>C\<^sub>L T (selfbutter (ket t)) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L step_op h (p!n)\<close>
      by (rule step_op_keeps)
  qed
  have weightQ: \<open>step_weight S (p!n) (Q n *\<^sub>V v) \<le> step_weight S (p!n) v\<close> if \<open>n < length p\<close> for n v
  proof (cases \<open>p!n\<close>)
    case (ProgramStep U)
    then show ?thesis
      by simp
  next
    case (QueryStep X Y)
    have c: \<open>X (Proj (ket_invariant S)) o\<^sub>C\<^sub>L Q n = Q n o\<^sub>C\<^sub>L X (Proj (ket_invariant S))\<close>
      unfolding Q_def P_def
    proof (rule commute_sum)
      fix t
      assume \<open>t \<in> {t. c t \<le> n}\<close>
      then have \<open>step_keeps T t (p!n)\<close>
        using keeps that by simp
      then have \<open>compatible X T\<close>
        using QueryStep by simp
      then show \<open>X (Proj (ket_invariant S)) o\<^sub>C\<^sub>L T (selfbutter (ket t)) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L X (Proj (ket_invariant S))\<close>
        by (rule swap_registers)
    qed
    have \<open>norm (X (Proj (ket_invariant S)) *\<^sub>V (Q n *\<^sub>V v)) = norm (Q n *\<^sub>V (X (Proj (ket_invariant S)) *\<^sub>V v))\<close>
      using commute_apply[OF c] by simp
    also have \<open>\<dots> \<le> norm (X (Proj (ket_invariant S)) *\<^sub>V v)\<close>
      by (rule Q_le)
    finally show ?thesis
      using QueryStep by simp
  qed
  have induct: \<open>sqrt (Nsq n) \<le> 2 * (\<Sum>j<n. w j)\<close> if \<open>n \<le> length p\<close> for n
    using that
  proof (induction n)
    case 0
    have \<open>Nsq 0 = 0\<close>
      unfolding Nsq_def \<delta>_def e1_def e2_def by (rule sum.neutral) auto
    then show ?case
      by simp
  next
    case (Suc n)
    then have n: \<open>n < length p\<close>
      by simp
    have vs: \<open>contractive_step (p!n)\<close>
      using vp n by (simp add: contractive_program_def list_all_length)
    have ex: \<open>exec_program h (take (Suc n) p) \<psi> = exec_program_step h (p!n) (exec_program h (take n p) \<psi>)\<close> for h
      using n by (simp add: take_Suc_conv_app_nth exec_program_append)
    define U1 U2 where \<open>U1 = step_op h1 (p!n)\<close> and \<open>U2 = step_op h2 (p!n)\<close>
    have QU1: \<open>Q n *\<^sub>V (U1 *\<^sub>V v) = U1 *\<^sub>V (Q n *\<^sub>V v)\<close> for v
      unfolding U1_def using commute_apply[OF commQ[OF n, of h1]] by simp
    have QU2: \<open>Q n *\<^sub>V (U2 *\<^sub>V v) = U2 *\<^sub>V (Q n *\<^sub>V v)\<close> for v
      unfolding U2_def using commute_apply[OF commQ[OF n, of h2]] by simp
    have d: \<open>Q n *\<^sub>V \<delta> (Suc n) = (U1 *\<^sub>V (Q n *\<^sub>V e1 n) - U1 *\<^sub>V (Q n *\<^sub>V e2 n)) + (U1 *\<^sub>V (Q n *\<^sub>V e2 n) - U2 *\<^sub>V (Q n *\<^sub>V e2 n))\<close>
      by (simp add: \<delta>_def e1_def e2_def ex exec_step_op U1_def U2_def cblinfun.diff_right flip: QU1 QU2 U1_def U2_def)
    have b1: \<open>norm (U1 *\<^sub>V (Q n *\<^sub>V e1 n) - U1 *\<^sub>V (Q n *\<^sub>V e2 n)) \<le> norm (Q n *\<^sub>V \<delta> n)\<close>
      using norm_exec_step_diff[OF vs, of h1 \<open>Q n *\<^sub>V e1 n\<close> \<open>Q n *\<^sub>V e2 n\<close>]
      by (simp add: exec_step_op U1_def \<delta>_def cblinfun.diff_right)
    have b2: \<open>norm (U1 *\<^sub>V (Q n *\<^sub>V e2 n) - U2 *\<^sub>V (Q n *\<^sub>V e2 n)) \<le> 2 * w n\<close>
    proof -
      have \<open>norm (U1 *\<^sub>V (Q n *\<^sub>V e2 n) - U2 *\<^sub>V (Q n *\<^sub>V e2 n)) \<le> 2 * step_weight S (p!n) (Q n *\<^sub>V e2 n)\<close>
        using step_diff_oracles[OF vs agree, where v=\<open>Q n *\<^sub>V e2 n\<close>] by (simp add: exec_step_op U1_def U2_def)
      also have \<open>\<dots> \<le> 2 * w n\<close>
        using weightQ[OF n] by (simp add: w_def)
      finally show ?thesis .
    qed
    have y: \<open>norm (Q n *\<^sub>V \<delta> (Suc n)) \<le> norm (Q n *\<^sub>V \<delta> n) + 2 * w n\<close>
      unfolding d using norm_triangle_ineq[of \<open>U1 *\<^sub>V (Q n *\<^sub>V e1 n) - U1 *\<^sub>V (Q n *\<^sub>V e2 n)\<close>
          \<open>U1 *\<^sub>V (Q n *\<^sub>V e2 n) - U2 *\<^sub>V (Q n *\<^sub>V e2 n)\<close>] b1 b2 by linarith
    have \<open>sqrt (Nsq (Suc n)) \<le> sqrt (Nsq n) + 2 * w n\<close>
      unfolding Nsq_Suc[of n] Nsq_split[of n] by (rule sqrt_step) (use Ast0 w0 y in auto)
    also have \<open>\<dots> \<le> 2 * (\<Sum>j<n. w j) + 2 * w n\<close>
      using Suc.IH n by simp
    finally show ?case
      by (simp add: distrib_left)
  qed
  have \<open>Nsq (length p) = (\<Sum>t\<in>UNIV. (norm (P t *\<^sub>V \<delta> (c t)))\<^sup>2)\<close>
    unfolding Nsq_def by (rule sum.cong) (simp_all add: cle)
  then show ?thesis
    using induct[of \<open>length p\<close>] by (simp add: P_def \<delta>_def e1_def e2_def w_def)
qed

theorem exposure_stopped:
  fixes E :: \<open>'s::finite \<Rightarrow> 's \<Rightarrow> 'y::ab_group_add\<close>
    and T :: \<open>'t::finite update \<Rightarrow> 'mem update\<close>
    and Pi :: \<open>'t \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>register T\<close>
  assumes vp: \<open>contractive_program p\<close> and n1: \<open>norm \<psi> \<le> 1\<close>
  assumes nPi: \<open>\<And>t. norm (Pi t) \<le> 1\<close>
  assumes planted: \<open>\<And>s x. x \<noteq> s \<Longrightarrow> E s x = 0\<close>
  assumes cle: \<open>\<And>t. c t \<le> length p\<close>
  assumes keeps: \<open>\<And>t j. c t \<le> j \<Longrightarrow> j < length p \<Longrightarrow> step_keeps T t (p!j)\<close>
  assumes kill: \<open>\<And>t. Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (\<lambda>_. 0) (take (c t) p) \<psi>) = 0\<close>
  shows \<open>(\<Sum>s\<in>UNIV. \<Sum>t\<in>UNIV. (norm (Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (c t) p) \<psi>)))\<^sup>2)
       \<le> 4 * (real (query_count p))\<^sup>2\<close>
proof -
  define W where \<open>W s = 2 * (\<Sum>j<length p. step_weight {s} (p!j) (exec_program (\<lambda>_. 0::'y) (take j p) \<psi>))\<close> for s
  have per_s: \<open>(\<Sum>t\<in>UNIV. (norm (Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (c t) p) \<psi>)))\<^sup>2) \<le> (W s)\<^sup>2\<close> for s
  proof -
    define D where \<open>D t = T (selfbutter (ket t)) *\<^sub>V (exec_program (E s) (take (c t) p) \<psi> - exec_program (\<lambda>_. 0) (take (c t) p) \<psi>)\<close> for t
    have one: \<open>norm (Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (c t) p) \<psi>)) \<le> norm (D t)\<close> for t
    proof -
      have \<open>Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (c t) p) \<psi>) = Pi t *\<^sub>V D t\<close>
        using kill[of t] by (simp add: D_def cblinfun.diff_right)
      also have \<open>norm \<dots> \<le> norm (Pi t) * norm (D t)\<close>
        by (rule norm_cblinfun)
      also have \<open>\<dots> \<le> 1 * norm (D t)\<close>
        using nPi[of t] by (intro mult_right_mono) auto
      finally show ?thesis
        by simp
    qed
    have \<open>(\<Sum>t\<in>UNIV. (norm (Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (c t) p) \<psi>)))\<^sup>2)
        \<le> (\<Sum>t\<in>UNIV. (norm (D t))\<^sup>2)\<close>
      by (intro sum_mono power_mono one) simp
    also have \<open>\<dots> \<le> (W s)\<^sup>2\<close>
    proof -
      have \<open>sqrt (\<Sum>t\<in>UNIV. (norm (D t))\<^sup>2) \<le> W s\<close>
        unfolding D_def W_def by (rule stopped_hybrid[OF _ vp _ cle keeps]) (simp_all add: planted)
      moreover have \<open>(\<Sum>t\<in>UNIV. (norm (D t))\<^sup>2) \<ge> 0\<close>
        by (rule sum_nonneg) simp
      ultimately have \<open>(sqrt (\<Sum>t\<in>UNIV. (norm (D t))\<^sup>2))\<^sup>2 \<le> (W s)\<^sup>2\<close>
        by (intro power_mono) simp_all
      moreover have \<open>(sqrt (\<Sum>t\<in>UNIV. (norm (D t))\<^sup>2))\<^sup>2 = (\<Sum>t\<in>UNIV. (norm (D t))\<^sup>2)\<close>
        by (rule real_sqrt_pow2) (rule sum_nonneg, simp)
      ultimately show ?thesis
        by simp
    qed
    finally show ?thesis .
  qed
  have \<open>(\<Sum>s\<in>UNIV. (W s)\<^sup>2) \<le> 4 * (real (query_count p))\<^sup>2\<close>
    unfolding W_def by (rule hybrid_weight_bound[OF vp n1]) auto
  moreover have \<open>(\<Sum>s\<in>UNIV. \<Sum>t\<in>UNIV. (norm (Pi t *\<^sub>V (T (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (c t) p) \<psi>)))\<^sup>2)
      \<le> (\<Sum>s\<in>UNIV. (W s)\<^sup>2)\<close>
    by (rule sum_mono) (rule per_s)
  ultimately show ?thesis
    by linarith
qed

end
