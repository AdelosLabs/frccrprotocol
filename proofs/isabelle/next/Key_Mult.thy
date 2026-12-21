theory Key_Mult
  imports Key_Sqrt Safety
begin

text \<open>All accounts at once. \<open>keyed_oracle_sqrt\<close> replaces one key's part of the oracle, and the paper applies it once per
  honest account, so its key term carries a factor \<open>U\<close>: \<open>2UQ/\<surd>K\<close>. The hybrid behind it only uses the disjointness
  of the sets \<open>S k\<close> to say that one query's weight, summed over keys, is at most one. Any bound on how many key
  sets share a point works the same way: if every point lies in at most \<open>m\<close> of them, the weights add to at most
  \<open>m\<close>, and the key term becomes \<open>2q\<surd>m/\<surd>K\<close>.

  Take the key to be the whole tuple of the \<open>U\<close> accounts' keys, and its set the union of their sets. A point lies
  in one account's set for at most one key value, so it lies in the union for at most \<open>U K\<^sup>U\<^sup>-\<^sup>1\<close> tuples out of
  \<open>K\<^sup>U\<close>. The term is \<open>2q\<surd>(U/K)\<close>: the factor \<open>U\<close> moves under the square root, and in probability the key costs
  \<open>4q\<^sup>2U/K\<close> instead of \<open>4q\<^sup>2U\<^sup>2/K\<close>.\<close>

lemma weights_sum_le_mult:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
  assumes [register]: \<open>register X\<close>
  assumes mult: \<open>\<And>x. (\<Sum>k\<in>UNIV. if x \<in> S k then 1 else 0) \<le> m\<close>
  shows \<open>(\<Sum>k\<in>UNIV. (norm (X (Proj (ket_invariant (S k))) *\<^sub>V e))\<^sup>2) \<le> m * (norm e)\<^sup>2\<close>
proof -
  define \<mu> where \<open>\<mu> x = measurement_probability X e x\<close> for x
  have \<mu>0: \<open>\<mu> x \<ge> 0\<close> for x
    by (simp add: \<mu>_def measurement_probability_nonneg)
  have \<open>(\<Sum>k\<in>UNIV. (norm (X (Proj (ket_invariant (S k))) *\<^sub>V e))\<^sup>2) = (\<Sum>k\<in>UNIV. \<Sum>x\<in>S k. \<mu> x)\<close>
    by (simp add: \<mu>_def measurement_probability_sum)
  also have \<open>\<dots> = (\<Sum>k\<in>UNIV. \<Sum>x\<in>UNIV. if x \<in> S k then \<mu> x else 0)\<close>
    by (simp add: sum.If_cases Int_absorb1)
  also have \<open>\<dots> = (\<Sum>x\<in>UNIV. \<Sum>k\<in>UNIV. if x \<in> S k then \<mu> x else 0)\<close>
    by (rule sum.swap)
  also have \<open>\<dots> = (\<Sum>x\<in>UNIV. (\<Sum>k\<in>UNIV. if x \<in> S k then 1 else 0) * \<mu> x)\<close>
    by (rule sum.cong[OF refl], subst sum_distrib_right, rule sum.cong[OF refl], simp)
  also have \<open>\<dots> \<le> (\<Sum>x\<in>UNIV. m * \<mu> x)\<close>
    by (intro sum_mono mult_right_mono mult \<mu>0)
  also have \<open>\<dots> = m * (\<Sum>x\<in>UNIV. \<mu> x)\<close>
    by (simp add: sum_distrib_left)
  also have \<open>(\<Sum>x\<in>UNIV. \<mu> x) = (norm e)\<^sup>2\<close>
    by (simp add: \<mu>_def measurement_probability_sum)
  finally show ?thesis .
qed

theorem key_hybrid_mult:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and h :: \<open>'x \<Rightarrow> 'y::ab_group_add\<close>
    and mid :: \<open>'k \<Rightarrow> 'x \<Rightarrow> 'y\<close>
  assumes vp: \<open>contractive_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes agree: \<open>\<And>k x. x \<notin> S k \<Longrightarrow> mid k x = h x\<close>
  assumes mult: \<open>\<And>x. (\<Sum>k\<in>UNIV. if x \<in> S k then 1 else 0) \<le> m\<close>
  shows \<open>(\<Sum>k\<in>UNIV. (norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>))\<^sup>2) \<le> 4 * m * (real (query_count p))\<^sup>2\<close>
proof -
  define e where \<open>e j = exec_program h (take j p) \<psi>\<close> for j
  define A where \<open>A = {j. j < length p \<and> is_QueryStep (p!j)}\<close>
  define w where \<open>w k j = step_weight (S k) (p!j) (e j)\<close> for k j
  have finA: \<open>finite A\<close>
    by (simp add: A_def)
  have cardA: \<open>card A = query_count p\<close>
    by (simp add: A_def card_query_steps)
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
  have per_j: \<open>(\<Sum>k\<in>UNIV. (w k j)\<^sup>2) \<le> m\<close> if \<open>j \<in> A\<close> for j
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
    have m0: \<open>m \<ge> 0\<close>
    proof -
    have \<open>0 \<le> (\<Sum>k\<in>(UNIV :: 'k set). if undefined \<in> S k then 1 else 0 :: real)\<close>
      by (rule sum_nonneg) simp
    then show ?thesis
      using mult[of undefined] by linarith
  qed
    have \<open>(\<Sum>k\<in>UNIV. (w k j)\<^sup>2) \<le> m * (norm (e j))\<^sup>2\<close>
      using weights_sum_le_mult[of X S m \<open>e j\<close>] mult by (simp add: w_def step)
    also have \<open>\<dots> \<le> m * 1\<close>
      using ne m0 by (intro mult_left_mono) (simp_all add: power_le_one)
    finally show ?thesis
      by simp
  qed
  have \<open>(\<Sum>k\<in>UNIV. (norm (exec_program (mid k) p \<psi> - exec_program h p \<psi>))\<^sup>2)
      \<le> (\<Sum>k\<in>UNIV. 4 * real (query_count p) * (\<Sum>j\<in>A. (w k j)\<^sup>2))\<close>
    by (rule sum_mono) (rule sq_k)
  also have \<open>\<dots> = 4 * real (query_count p) * (\<Sum>j\<in>A. \<Sum>k\<in>UNIV. (w k j)\<^sup>2)\<close>
    by (simp add: sum_distrib_left sum.swap[of _ UNIV A])
  also have \<open>\<dots> \<le> 4 * real (query_count p) * (\<Sum>j\<in>A. m)\<close>
    by (intro mult_left_mono sum_mono per_j) auto
  also have \<open>\<dots> = 4 * m * (real (query_count p))\<^sup>2\<close>
    by (simp add: cardA power2_eq_square)
  finally show ?thesis .
qed

theorem keyed_oracle_sqrt_mult:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and realo mid :: \<open>'k \<Rightarrow> ('x \<Rightarrow> 'y::{finite,ab_group_add}) \<Rightarrow> ('x \<Rightarrow> 'y)\<close>
    and R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes vp: \<open>valid_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes [register]: \<open>register R\<close>
  assumes agree: \<open>\<And>k h x. x \<notin> S k \<Longrightarrow> mid k h x = h x\<close>
  assumes mult: \<open>\<And>x. (\<Sum>k\<in>UNIV. if x \<in> S k then 1 else 0) \<le> m\<close>
  assumes relabel: \<open>\<And>k. \<exists>\<pi>. bij \<pi> \<and> (\<forall>h. realo k (\<pi> h) = mid k h)\<close>
  shows \<open>sqrt ((\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo k h) p \<psi>) x) / (CARD('k) * CARD('x \<Rightarrow> 'y)))
       \<le> sqrt ((\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y))
         + 2 * real (query_count p) * sqrt m / sqrt CARD('k)\<close>
proof -
  define F where \<open>F g = (\<Sum>x\<in>E. measurement_probability R (exec_program g p \<psi>) x)\<close> for g
  define d where \<open>d k h = norm (exec_program (mid k h) p \<psi> - exec_program h p \<psi>)\<close> for k h
  define K :: real where \<open>K = CARD('k)\<close>
  define M :: real where \<open>M = CARD('x \<Rightarrow> 'y)\<close>
  define q :: real where \<open>q = real (query_count p)\<close>
  define I where \<open>I = (UNIV :: 'k set) \<times> (UNIV :: ('x \<Rightarrow> 'y) set)\<close>
  have K0: \<open>K > 0\<close> and M0: \<open>M > 0\<close> and q0: \<open>q \<ge> 0\<close>
    by (simp_all add: K_def M_def q_def)
  have m0: \<open>m \<ge> 0\<close>
  proof -
    have \<open>0 \<le> (\<Sum>k\<in>(UNIV :: 'k set). if undefined \<in> S k then 1 else 0 :: real)\<close>
      by (rule sum_nonneg) simp
    then show ?thesis
      using mult[of undefined] by linarith
  qed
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
  have hyb: \<open>(\<Sum>k\<in>UNIV. (d k h)\<^sup>2) \<le> 4 * m * q\<^sup>2\<close> for h
    unfolding d_def q_def
    by (rule key_hybrid_mult[OF valid_contractive[OF vp] n1, where S=S and mid=\<open>\<lambda>k. mid k h\<close> and h=h])
      (simp_all add: agree mult)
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
  also have \<open>L2_set (\<lambda>i. d (fst i) (snd i)) I \<le> sqrt (M * (4 * m * q\<^sup>2))\<close>
  proof -
    have \<open>(\<Sum>i\<in>I. (d (fst i) (snd i))\<^sup>2) = (\<Sum>k\<in>(UNIV::'k set). \<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). (d k h)\<^sup>2)\<close>
      unfolding I_def UNIV_Times_UNIV using sum_pairs[of \<open>\<lambda>k h. (d k h)\<^sup>2\<close>] by simp
    also have \<open>\<dots> = (\<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). \<Sum>k\<in>UNIV. (d k h)\<^sup>2)\<close>
      by (rule sum.swap)
    also have \<open>\<dots> \<le> (\<Sum>h\<in>(UNIV::('x \<Rightarrow> 'y) set). 4 * m * q\<^sup>2)\<close>
      by (rule sum_mono) (rule hyb)
    also have \<open>\<dots> = M * (4 * m * q\<^sup>2)\<close>
      by (simp add: M_def)
    finally show ?thesis
      unfolding L2_set_def by (rule real_sqrt_le_mono)
  qed
  finally have main: \<open>sqrt (\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) \<le> sqrt (K * (\<Sum>h\<in>UNIV. F h)) + sqrt (M * (4 * m * q\<^sup>2))\<close>
    by (simp add: real_sum)
  have KM: \<open>sqrt (K * M) > 0\<close>
    using K0 M0 by simp
  have \<open>sqrt ((\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) / (K * M)) = sqrt (\<Sum>k\<in>UNIV. \<Sum>h\<in>UNIV. F (realo k h)) / sqrt (K * M)\<close>
    by (simp add: real_sqrt_divide)
  also have \<open>\<dots> \<le> (sqrt (K * (\<Sum>h\<in>UNIV. F h)) + sqrt (M * (4 * m * q\<^sup>2))) / sqrt (K * M)\<close>
    using main KM by (intro divide_right_mono) auto
  also have \<open>\<dots> = sqrt ((\<Sum>h\<in>UNIV. F h) / M) + 2 * q * sqrt m / sqrt K\<close>
  proof -
    have a: \<open>sqrt (K * (\<Sum>h\<in>UNIV. F h)) / sqrt (K * M) = sqrt ((\<Sum>h\<in>UNIV. F h) / M)\<close>
      using K0 M0 by (simp add: real_sqrt_mult real_sqrt_divide)
    have b: \<open>sqrt (M * (4 * m * q\<^sup>2)) / sqrt (K * M) = 2 * q * sqrt m / sqrt K\<close>
    proof -
      have \<open>sqrt (M * (4 * m * q\<^sup>2)) = sqrt M * (2 * q * sqrt m)\<close>
        using q0 M0 m0 by (simp add: real_sqrt_mult)
      then show ?thesis
        using K0 M0 by (simp add: real_sqrt_mult)
    qed
    show ?thesis
      by (simp add: add_divide_distrib a b)
  qed
  finally show ?thesis
    by (simp add: F_def K_def M_def q_def)
qed

text \<open>Counting tuples: exactly a \<open>1/K\<close> share of them has a given key in a given place.\<close>

lemma count_tuples_at:
  fixes k :: \<open>'k::finite\<close> and u :: 'u
  assumes fin: \<open>finite (UNIV :: ('u \<Rightarrow> 'k) set)\<close>
  shows \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if \<kappa> u = k then 1 else 0 :: real) = real CARD('u \<Rightarrow> 'k) / CARD('k)\<close>
proof -
  have \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). \<Sum>s\<in>UNIV. if (\<kappa>(u := s)) u = k then 1 else 0 :: real)
      = real CARD('k) * (\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if \<kappa> u = k then 1 else 0)\<close>
    by (rule sum_fun_upd[OF fin])
  moreover have \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). \<Sum>s\<in>UNIV. if (\<kappa>(u := s)) u = k then 1 else 0 :: real) = real CARD('u \<Rightarrow> 'k)\<close>
    by simp
  ultimately show ?thesis
    by (simp add: field_simps)
qed

lemma tuple_mult:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x set\<close>
  assumes fin: \<open>finite (UNIV :: ('u::finite \<Rightarrow> 'k) set)\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  shows \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if x \<in> (\<Union>u. S (\<kappa> u)) then 1 else 0 :: real)
         \<le> real CARD('u) * real CARD('u \<Rightarrow> 'k) / CARD('k)\<close>
proof -
  have one: \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if x \<in> S (\<kappa> u) then 1 else 0 :: real) \<le> real CARD('u \<Rightarrow> 'k) / CARD('k)\<close> for u
  proof (cases \<open>\<exists>k0. x \<in> S k0\<close>)
    case True
    then obtain k0 where k0: \<open>x \<in> S k0\<close>
      by blast
    have \<open>x \<in> S k \<longleftrightarrow> k = k0\<close> for k
      using disj[of k k0] k0 by blast
    then have \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if x \<in> S (\<kappa> u) then 1 else 0 :: real)
        = (\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if \<kappa> u = k0 then 1 else 0)\<close>
      by simp
    also have \<open>\<dots> = real CARD('u \<Rightarrow> 'k) / CARD('k)\<close>
      by (rule count_tuples_at[OF fin])
    finally show ?thesis
      by simp
  next
    case False
    then show ?thesis
      by simp
  qed
  have \<open>(\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if x \<in> (\<Union>u. S (\<kappa> u)) then 1 else 0 :: real)
      \<le> (\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). \<Sum>u\<in>UNIV. if x \<in> S (\<kappa> u) then 1 else 0)\<close>
  proof (rule sum_mono)
    fix \<kappa> :: \<open>'u \<Rightarrow> 'k\<close>
    show \<open>(if x \<in> (\<Union>u. S (\<kappa> u)) then 1 else 0 :: real) \<le> (\<Sum>u\<in>UNIV. if x \<in> S (\<kappa> u) then 1 else 0)\<close>
    proof (cases \<open>x \<in> (\<Union>u. S (\<kappa> u))\<close>)
      case True
      then obtain u where u: \<open>x \<in> S (\<kappa> u)\<close>
        by blast
      have \<open>(if x \<in> S (\<kappa> u) then 1 else 0 :: real) \<le> (\<Sum>u\<in>UNIV. if x \<in> S (\<kappa> u) then 1 else 0)\<close>
        by (rule member_le_sum) auto
      then show ?thesis
        using True u by simp
    next
      case False
      then show ?thesis
        by (simp add: sum_nonneg)
    qed
  qed
  also have \<open>\<dots> = (\<Sum>u\<in>UNIV. \<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if x \<in> S (\<kappa> u) then 1 else 0)\<close>
    by (rule sum.swap)
  also have \<open>\<dots> \<le> (\<Sum>u\<in>(UNIV :: 'u set). real CARD('u \<Rightarrow> 'k) / CARD('k))\<close>
    by (rule sum_mono) (rule one)
  also have \<open>\<dots> = real CARD('u) * real CARD('u \<Rightarrow> 'k) / CARD('k)\<close>
    by simp
  finally show ?thesis .
qed

text \<open>The key hop for all honest accounts in one step. \<open>\<kappa>\<close> assigns each of the \<open>U = CARD('u)\<close> accounts its key;
  \<open>mid \<kappa> h\<close> agrees with \<open>h\<close> outside the union of their sets, and \<open>realo \<kappa>\<close> is a relabelling of it, as in
  \<open>keyed_oracle_sqrt\<close>. The key term is \<open>2q\<surd>(U/K)\<close> in place of the per-account \<open>2qU/\<surd>K\<close>.\<close>

theorem keyed_oracle_sqrt_accounts:
  fixes S :: \<open>'k::finite \<Rightarrow> 'x::finite set\<close>
    and realo mid :: \<open>('u::finite \<Rightarrow> 'k) \<Rightarrow> ('x \<Rightarrow> 'y::{finite,ab_group_add}) \<Rightarrow> ('x \<Rightarrow> 'y)\<close>
    and R :: \<open>'a::finite update \<Rightarrow> 'mem update\<close>
  assumes vp: \<open>valid_program p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes [register]: \<open>register R\<close>
  assumes agree: \<open>\<And>\<kappa> h x. x \<notin> (\<Union>u. S (\<kappa> u)) \<Longrightarrow> mid \<kappa> h x = h x\<close>
  assumes disj: \<open>\<And>k k'. k \<noteq> k' \<Longrightarrow> S k \<inter> S k' = {}\<close>
  assumes relabel: \<open>\<And>\<kappa>. \<exists>\<pi>. bij \<pi> \<and> (\<forall>h. realo \<kappa> (\<pi> h) = mid \<kappa> h)\<close>
  shows \<open>sqrt ((\<Sum>\<kappa>\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo \<kappa> h) p \<psi>) x) / (CARD('u \<Rightarrow> 'k) * CARD('x \<Rightarrow> 'y)))
       \<le> sqrt ((\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y))
         + 2 * real (query_count p) * sqrt (CARD('u) / CARD('k))\<close>
proof -
  have mu: \<open>\<And>x. (\<Sum>\<kappa>\<in>(UNIV :: ('u \<Rightarrow> 'k) set). if x \<in> (\<Union>u. S (\<kappa> u)) then 1 else 0 :: real)
      \<le> real CARD('u) * real CARD('u \<Rightarrow> 'k) / CARD('k)\<close>
    by (rule tuple_mult[OF finite_class.finite_UNIV disj])
  have main: \<open>sqrt ((\<Sum>\<kappa>\<in>UNIV. \<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program (realo \<kappa> h) p \<psi>) x) / (CARD('u \<Rightarrow> 'k) * CARD('x \<Rightarrow> 'y)))
       \<le> sqrt ((\<Sum>h\<in>UNIV. \<Sum>x\<in>E. measurement_probability R (exec_program h p \<psi>) x) / CARD('x \<Rightarrow> 'y))
         + 2 * real (query_count p) * sqrt (real CARD('u) * real CARD('u \<Rightarrow> 'k) / CARD('k)) / sqrt CARD('u \<Rightarrow> 'k)\<close>
    by (rule keyed_oracle_sqrt_mult[where S=\<open>\<lambda>\<kappa>::'u \<Rightarrow> 'k. \<Union>u. S (\<kappa> u)\<close>])
      (fact vp | fact n1 | fact agree | fact relabel | fact mu | simp)+
  have C0: \<open>real CARD('u \<Rightarrow> 'k) > 0\<close>
    by simp
  have eq: \<open>sqrt (real CARD('u) * real CARD('u \<Rightarrow> 'k) / real CARD('k)) / sqrt (real CARD('u \<Rightarrow> 'k)) = sqrt (CARD('u) / CARD('k))\<close>
    using C0 by (simp add: real_sqrt_mult real_sqrt_divide)
  have eq2: \<open>2 * real (query_count p) * sqrt (real CARD('u) * real CARD('u \<Rightarrow> 'k) / real CARD('k)) / sqrt (real CARD('u \<Rightarrow> 'k))
      = 2 * real (query_count p) * sqrt (CARD('u) / CARD('k))\<close>
    by (metis eq times_divide_eq_right)
  show ?thesis
    using main eq2 by linarith
qed

end
