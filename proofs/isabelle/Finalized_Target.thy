section \<open>\<open>Finalized_Target\<close> – fresh search against targets fixed at a cut\<close>

text \<open>The search of \<open>Find_Set\<close> with the two changes the finalized-target lemma needs:
  each input carries its own target set (an input that is not fresh has the empty set), and the
  run may start in any state, so the database may already hold a hit when the targets are fixed.
  The loss of the start is its distance from the invariant, carried through the run unchanged.\<close>

theory Finalized_Target
  imports Find_Set
begin

context compressed_oracle begin

subsection \<open>Per-input targets\<close>

text \<open>\<^term>\<open>B x\<close> is the set of outputs that would make \<^term>\<open>x\<close> a win. For FR-CCR it is the target set
  \<open>C\<close> when \<^term>\<open>x\<close> is fresh and empty otherwise.\<close>

definition \<open>no_fresh_hit B = {(x::'x,y::'y,D::'x\<rightharpoonup>'y). \<forall>x'. D x' \<notin> Some ` B x'}\<close>
definition \<open>no_fresh_hit' B = {D::'x\<rightharpoonup>'y. \<forall>x'. D x' \<notin> Some ` B x'}\<close>

lemma no_fresh_hit_no_fresh_hit': \<open>no_fresh_hit B = UNIV \<times> UNIV \<times> no_fresh_hit' B\<close>
  by (auto simp: no_fresh_hit_def no_fresh_hit'_def)

lemma empty_in_no_fresh_hit'[simp]: \<open>Map.empty \<in> no_fresh_hit' B\<close>
  by (simp add: no_fresh_hit'_def)

lemma preserves_no_fresh_hit':
  assumes card_B: \<open>\<And>x. card (B x) \<le> k\<close>
  shows \<open>preserves_ket query' (no_fresh_hit B) (no_fresh_hit B) (5 * sqrt k / sqrt N)\<close>
proof -
  define K where \<open>K x = ket_invariant {(x,y::'y,D::'x\<rightharpoonup>'y) | y D. \<forall>x'\<in>-{x}. D x' \<notin> Some ` B x'}\<close> for x
  define Kd where \<open>Kd x D0 = ket_invariant {(x,y::'y,D::'x\<rightharpoonup>'y) | y D. (\<forall>x'\<noteq>x. D x' = D0 x')}\<close> for x D0
  have aux: \<open>\<forall>x'\<in>-{x}. D x' \<notin> Some ` B x' \<Longrightarrow>
         \<exists>D0. D0 x = None \<and> (\<forall>x'. D0 x' \<notin> Some ` B x') \<and> (\<forall>x'. x' \<noteq> x \<longrightarrow> D x' = D0 x')\<close> for D::\<open>'x\<rightharpoonup>'y\<close> and x
    by (rule exI[of _ \<open>D(x:=None)\<close>]) auto
  have K: \<open>K x = (SUP D0\<in>{D0. D0 x = None \<and> (\<forall>x'. D0 x' \<notin> Some ` B x')}. Kd x D0)\<close> for x
    using aux[where x=x] by (auto simp: K_def Kd_def simp flip: ket_invariant_SUP)
  define Kdx where \<open>Kdx x D0 x' = ket_invariant {(x::'x,y::'y,D::'x\<rightharpoonup>'y) | y D. D x' = D0 x'}\<close> for x D0 x'
  have Kd: \<open>Kd x D0 = (INF x'\<in>-{x}. Kdx x D0 x')\<close> for x D0
    unfolding Kd_def Kdx_def
    apply (subst ket_invariant_INF[symmetric])
    apply (rule arg_cong[where f=ket_invariant])
    by auto
  have Kdx: \<open>Kdx x D0 x' = lift_invariant reg_1_3 (ket_invariant {x}) \<sqinter> lift_invariant (reg_3_3 o function_at x') (ket_invariant {D0 x'})\<close> for x D0 x'
    unfolding Kdx_def reg_3_3_def reg_1_3_def
    apply (simp add: lift_invariant_comp)
    apply (subst lift_invariant_function_at_ket_inv)
    apply (subst lift_Snd_ket_inv)
    apply (subst lift_Snd_ket_inv)
    apply (subst lift_Fst_ket_inv)
    apply (subst ket_invariant_inter)
    apply (rule arg_cong[where f=ket_invariant])
    by auto

  show ?thesis
  proof (rule inv_split_reg_query'[where X=\<open>reg_1_3\<close> and Y=\<open>reg_2_3\<close> and H=\<open>reg_3_3\<close> and K=K
        and ?I1.0=\<open>\<lambda>x. ket_invariant (UNIV \<times> -(Some ` B x))\<close> and ?J1.0=\<open>\<lambda>x. ket_invariant (UNIV \<times> -(Some ` B x))\<close>])
    show \<open>query' = (reg_1_3;(reg_2_3;reg_3_3)) query'\<close>
      by (simp add: pair_Fst_Snd reg_1_3_def reg_2_3_def reg_3_3_def)
    show \<open>compatible reg_1_3 reg_2_3\<close> \<open>compatible reg_1_3 reg_3_3\<close> \<open>compatible reg_2_3 reg_3_3\<close>
      by simp_all
    show \<open>compatible_register_invariant reg_2_3 (K x)\<close> for x
      unfolding K Kd Kdx
      apply (rule compatible_register_invariant_SUP, simp)
      apply (rule compatible_register_invariant_INF, simp)
      apply (rule compatible_register_invariant_inter, simp)
       apply (rule compatible_register_invariant_compatible_register)
       apply simp
      apply (rule compatible_register_invariant_compatible_register)
      by simp
    show \<open>compatible_register_invariant (reg_3_3 o function_at x) (K x)\<close> for x
      unfolding K Kd Kdx
      apply (rule compatible_register_invariant_SUP, simp)
      apply (rule compatible_register_invariant_INF, simp)
      apply (rule compatible_register_invariant_inter, simp)
       apply (rule compatible_register_invariant_compatible_register)
       apply simp
      apply (rule compatible_register_invariant_compatible_register)
      by simp
    show \<open>ket_invariant (no_fresh_hit B)
          \<le> (SUP x. K x \<sqinter>
               lift_invariant (reg_2_3;reg_3_3 \<circ> function_at x) (ket_invariant (UNIV \<times> - (Some ` B x))))\<close>
      apply (simp add: K_def lift_Fst_ket_inv reg_1_3_def reg_2_3_def ket_invariant_inter ket_invariant_SUP[symmetric]
          lift_inv_prod lift_invariant_comp lift_invariant_function_at_ket_inv reg_3_3_def lift_Snd_ket_inv)
      unfolding no_fresh_hit_def
      by auto
    show \<open>K x \<sqinter> lift_invariant (reg_2_3;reg_3_3 \<circ> function_at x) (ket_invariant (UNIV \<times> - (Some ` B x)))
          \<le> ket_invariant (no_fresh_hit B)\<close> for x
      by (auto simp add: K_def lift_Fst_ket_inv reg_1_3_def reg_2_3_def ket_invariant_inter ket_invariant_SUP[symmetric]
          lift_inv_prod lift_invariant_comp lift_invariant_function_at_ket_inv reg_3_3_def lift_Snd_ket_inv
          no_fresh_hit_def)
    show \<open>orthogonal_spaces (K x) (K x')\<close> if \<open>x \<noteq> x'\<close> for x x'
      using that by (auto simp add: K_def)
    show \<open>preserves_ket query1' (UNIV \<times> - (Some ` B x)) (UNIV \<times> - (Some ` B x)) (5 * sqrt k / sqrt N)\<close> for x
      apply (rule preserve_query1'_simplified)
      using card_B[of x] by (auto simp: inj_vimage_image_eq vimage_Compl)
    show \<open>K x \<le> lift_invariant reg_1_3 (ket_invariant {x})\<close> for x
      by (auto simp add: K_def reg_1_3_def lift_Fst_ket_inv)
    show \<open>5 * sqrt k / sqrt N \<ge> 0\<close>
      by simp
  qed simp
qed

subsection \<open>A run that starts away from the invariant\<close>

text \<open>Unruh's \<open>dist_inv_induct\<close> starts inside the invariant. Here the start may be at any distance
  \<open>\<beta>\<close> from it, and the end is at most \<open>\<beta>\<close> plus the per-query losses: a program step keeps the
  distance, and a query adds its loss on top of it.\<close>

lemma dist_inv_induct_from:
  fixes "oracle" :: \<open>('x \<times> 'y \<times> ('x \<Rightarrow> 'y option)) update\<close>
  assumes \<open>compatible R Fst\<close>
  assumes \<open>(\<Sum>i<query_count program. g i) \<le> \<epsilon>\<close>
  assumes \<open>valid_program program\<close>
  assumes pres: \<open>\<And>X Y i. compatible X Y \<Longrightarrow> preserves ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle :: ('m \<times> _) update) (lift_invariant R I)
           (lift_invariant R I) (g i)\<close>
  assumes \<open>norm oracle \<le> 1\<close>
  assumes gpos: \<open>\<And>i. g i \<ge> 0\<close>
  shows \<open>dist_inv R I (exec_program_with oracle program \<psi>0) \<le> dist_inv R I \<psi>0 + \<epsilon> * norm \<psi>0\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  define f where \<open>f n = dist_inv R I \<psi>0 + norm \<psi>0 * (\<Sum>i<n. g i)\<close> for n
  from \<open>compatible R Fst\<close> have [register]: \<open>register R\<close>
    using compatible_register1 by blast
  have \<open>dist_inv R I (exec_program_with oracle program \<psi>0) \<le> f (query_count program)\<close>
  proof (insert \<open>valid_program program\<close>, induction program rule:rev_induct)
    case Nil
    then show ?case
      by (simp add: query_count_def f_def exec_program_with_def)
  next
    case (snoc program_step program)
    from snoc.prems have \<open>valid_program program\<close>
      using valid_program_append by blast
    from snoc.prems have \<open>valid_program_step program_step\<close>
      by (simp add: valid_program_append)
    define i where \<open>i = query_count program\<close>
    show ?case
    proof (cases program_step)
      case (ProgramStep U)
      with \<open>valid_program_step program_step\<close>
      have [iff]: \<open>isometry U\<close>
        by simp
      have \<open>preserves (Fst U) (lift_invariant R I) (lift_invariant R I) 0\<close>
        apply (rule_tac preserves_compatible[where F=Fst])
        using \<open>compatible R Fst\<close> compatible_register_invariant_compatible_register compatible_sym apply blast
        by simp
      then have \<open>dist_inv R I (Fst U *\<^sub>V exec_program_with oracle program \<psi>0) \<le> f i\<close>
        apply (rule dist_inv_leq_if_preserves[THEN order_trans])
        using snoc.IH[OF \<open>valid_program program\<close>]
        by (simp_all add: norm_isometry register_isometry query_count_def i_def)
      then show ?thesis
        by (simp add: ProgramStep exec_program_with_append i_def query_count_def)
    next
      case (QueryStep X Y)
      with \<open>valid_program_step program_step\<close>
      have [register]: \<open>compatible X Y\<close>
        by simp
      with pres have pres': \<open>preserves ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle) (lift_invariant R I)
           (lift_invariant R I) (g i)\<close>
        by fast
      have fg': \<open>norm ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle) * f i + g i * norm (exec_program_with oracle program \<psi>0) \<le> f (Suc i)\<close>
      proof -
        have n1: \<open>norm ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle) \<le> 1\<close>
          apply (subst register_norm[where a="oracle"])
          by (simp_all add: assms)
        have n2: \<open>norm (exec_program_with oracle program \<psi>0) \<le> norm \<psi>0\<close>
          by (rule norm_exec_program_with) (use \<open>valid_program program\<close> assms in simp_all)
        have s: \<open>f i + g i * norm \<psi>0 \<le> f (Suc i)\<close>
          by (simp add: f_def algebra_simps)
        have fpos: \<open>f i \<ge> 0\<close>
          unfolding f_def by (intro add_nonneg_nonneg dist_inv_pos mult_nonneg_nonneg norm_ge_zero sum_nonneg gpos)
        have ta: \<open>norm ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle) * f i \<le> f i\<close>
          using n1 fpos by (simp add: mult_left_le_one_le)
        have tb: \<open>g i * norm (exec_program_with oracle program \<psi>0) \<le> g i * norm \<psi>0\<close>
          using n2 gpos by (simp add: mult_left_mono)
        from ta tb s show ?thesis
          by linarith
      qed
      show ?thesis
        apply (simp add: QueryStep exec_program_with_append flip: i_def)
        using pres' apply (rule dist_inv_leq_if_preserves[THEN order_trans])
          apply (simp, simp)
        using snoc.IH[OF \<open>valid_program program\<close>, folded i_def]
        by (smt (verit, ccfv_SIG) fg' mult_left_mono norm_ge_zero)
    qed
  qed
  moreover have \<open>norm \<psi>0 * (\<Sum>i<query_count program. g i) \<le> \<epsilon> * norm \<psi>0\<close>
    by (metis mult.commute mult_right_mono[OF assms(2) norm_ge_zero])
  ultimately show ?thesis
    by (simp add: f_def)
qed

text \<open>An operator that commutes with every step of a program commutes with the whole run. Used with the
  projection onto one value of the cut record: after the cut, the branches run on their own.\<close>

lemma exec_program_with_commute:
  assumes \<open>\<And>step \<phi>. step \<in> set program \<Longrightarrow> exec_program_step_with oracle step (P *\<^sub>V \<phi>) = P *\<^sub>V exec_program_step_with oracle step \<phi>\<close>
  shows \<open>P *\<^sub>V exec_program_with oracle program \<psi> = exec_program_with oracle program (P *\<^sub>V \<psi>)\<close>
  using assms
proof (induction program arbitrary: \<psi>)
  case Nil
  then show ?case
    by (simp add: exec_program_with_def)
next
  case (Cons s p)
  have IH: \<open>P *\<^sub>V exec_program_with oracle p \<phi> = exec_program_with oracle p (P *\<^sub>V \<phi>)\<close> for \<phi>
    using Cons.prems by (intro Cons.IH) auto
  show ?case
    using IH[of \<open>exec_program_step_with oracle s \<psi>\<close>] Cons.prems[of s \<psi>]
    by (simp add: exec_program_with_def)
qed

subsection \<open>Helpers for a cut at a random time\<close>

text \<open>The per-query losses charged at the weight of the state at each query, rather than the starting weight.
  When the run is restricted to one branch of the cut record, these weights are the branch's own, and at any one
  time the branches are orthogonal.\<close>

lemma dist_inv_induct_steps:
  fixes "oracle" :: \<open>('x \<times> 'y \<times> ('x \<Rightarrow> 'y option)) update\<close>
  assumes \<open>compatible R Fst\<close>
  assumes \<open>valid_program program\<close>
  assumes pres: \<open>\<And>X Y. compatible X Y \<Longrightarrow> preserves ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle :: ('m \<times> _) update) (lift_invariant R I)
           (lift_invariant R I) g\<close>
  assumes \<open>norm oracle \<le> 1\<close>
  assumes gpos: \<open>g \<ge> 0\<close>
  shows \<open>dist_inv R I (exec_program_with oracle program \<psi>0) \<le> dist_inv R I \<psi>0
     + g * (\<Sum>j<length program. if is_QueryStep (program!j) then norm (exec_program_with oracle (take j program) \<psi>0) else 0)\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  from \<open>compatible R Fst\<close> have [register]: \<open>register R\<close>
    using compatible_register1 by blast
  show ?thesis
  proof (insert \<open>valid_program program\<close>, induction program rule: rev_induct)
    case Nil
    then show ?case
      by (simp add: exec_program_with_def)
  next
    case (snoc s p)
    from snoc.prems have vp: \<open>valid_program p\<close>
      using valid_program_append by blast
    from snoc.prems have vs: \<open>valid_program_step s\<close>
      by (simp add: valid_program_append)
    define S where \<open>S = (\<Sum>j<length p. if is_QueryStep (p!j) then norm (exec_program_with oracle (take j p) \<psi>0) else 0)\<close>
    define n where \<open>n = norm (exec_program_with oracle p \<psi>0)\<close>
    have IH: \<open>dist_inv R I (exec_program_with oracle p \<psi>0) \<le> dist_inv R I \<psi>0 + g * S\<close>
      using snoc.IH[OF vp] by (simp add: S_def)
    have inner: \<open>(\<Sum>j<length p. if is_QueryStep ((p@[s])!j) then norm (exec_program_with oracle (take j (p@[s])) \<psi>0) else 0) = S\<close>
      unfolding S_def by (rule sum.cong) (auto simp: nth_append)
    have sum_eq: \<open>(\<Sum>j<length (p@[s]). if is_QueryStep ((p@[s])!j) then norm (exec_program_with oracle (take j (p@[s])) \<psi>0) else 0)
        = S + (if is_QueryStep s then n else 0)\<close>
      using inner by (simp add: n_def)
    show ?case
    proof (cases s)
      case (ProgramStep U)
      with vs have [iff]: \<open>isometry U\<close>
        by simp
      have \<open>preserves (Fst U) (lift_invariant R I) (lift_invariant R I) 0\<close>
        apply (rule_tac preserves_compatible[where F=Fst])
        using \<open>compatible R Fst\<close> compatible_register_invariant_compatible_register compatible_sym apply blast
        by simp
      then have \<open>dist_inv R I (Fst U *\<^sub>V exec_program_with oracle p \<psi>0) \<le> dist_inv R I (exec_program_with oracle p \<psi>0)\<close>
        apply (rule dist_inv_leq_if_preserves[THEN order_trans])
        by (simp_all add: norm_isometry register_isometry)
      with IH sum_eq show ?thesis
        by (simp add: ProgramStep exec_program_with_append)
    next
      case (QueryStep X Y)
      with vs have [register]: \<open>compatible X Y\<close>
        by simp
      have n1: \<open>norm ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle) \<le> 1\<close>
        apply (subst register_norm[where a="oracle"])
        by (simp_all add: assms)
      have \<open>dist_inv R I ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle *\<^sub>V exec_program_with oracle p \<psi>0)
            \<le> norm ((Fst \<circ> X;(Fst \<circ> Y;Snd)) oracle) * dist_inv R I (exec_program_with oracle p \<psi>0) + g * n\<close>
        unfolding n_def by (rule dist_inv_leq_if_preserves[OF pres]) simp_all
      also have \<open>\<dots> \<le> dist_inv R I (exec_program_with oracle p \<psi>0) + g * n\<close>
        using n1 by (simp add: mult_left_le_one_le)
      also have \<open>\<dots> \<le> dist_inv R I \<psi>0 + g * (S + n)\<close>
        using IH by (simp add: distrib_left)
      finally show ?thesis
        using sum_eq by (simp add: QueryStep exec_program_with_append)
    qed
  qed
qed

text \<open>The values of a register split a state into orthogonal parts whose squared norms add up to the whole.\<close>

lemma sum_register_ket_norm:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'm update\<close>
  assumes [register]: \<open>register T\<close>
  shows \<open>(\<Sum>t\<in>UNIV. (norm (T (selfbutter (ket t)) *\<^sub>V v))\<^sup>2) = (norm v)\<^sup>2\<close>
  using measurement_probability_sum[OF assms, where F=UNIV and \<psi>=v]
  by (simp add: measurement_probability_def register_of_id butterfly_eq_proj)

text \<open>The distance from ``in branch \<open>t\<close>, the database is good'' is the distance of the branch alone.\<close>

lemma dist_inv_branch:
  assumes [register]: \<open>compatible T R\<close>
  shows \<open>dist_inv (T;R) (ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> S}) \<psi> = dist_inv R (ket_invariant S) (T (selfbutter (ket t)) *\<^sub>V \<psi>)\<close>
proof -
  have set: \<open>-{(t',d). t' = t \<longrightarrow> d \<in> S} = {t} \<times> (-S)\<close>
    by auto
  have \<open>Proj (- ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> S}) = selfbutter (ket t) \<otimes>\<^sub>o Proj (ket_invariant (-S))\<close>
    by (simp add: set ket_invariant_compl[symmetric] ket_invariant_tensor[symmetric] Proj_tensor_Proj[symmetric]
        Proj_ket_invariant_singleton)
  then have \<open>(T;R) (Proj (- ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> S})) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L R (Proj (- ket_invariant S))\<close>
    by (simp add: register_pair_apply ket_invariant_compl)
  also have \<open>\<dots> = R (Proj (- ket_invariant S)) o\<^sub>C\<^sub>L T (selfbutter (ket t))\<close>
    by (rule swap_registers) simp
  finally show ?thesis
    by (simp add: dist_inv_def)
qed

text \<open>Measuring the output together with the cut record, at value \<open>(x, t)\<close>, is measuring the output in branch \<open>t\<close>.\<close>

lemma measurement_probability_pair_branch:
  assumes [register]: \<open>compatible A T\<close>
  shows \<open>measurement_probability (A;T) v (x,t) = measurement_probability A (T (selfbutter (ket t)) *\<^sub>V v) x\<close>
proof -
  have \<open>proj (ket (x,t)) = selfbutter (ket x) \<otimes>\<^sub>o selfbutter (ket t)\<close>
    by (simp add: tensor_butterfly tensor_ell2_ket butterfly_eq_proj[symmetric])
  then have \<open>(A;T) (proj (ket (x,t))) = A (selfbutter (ket x)) o\<^sub>C\<^sub>L T (selfbutter (ket t))\<close>
    by (simp add: register_pair_apply)
  then show ?thesis
    by (simp add: measurement_probability_def butterfly_eq_proj)
qed

text \<open>Restricting to one branch never moves a state further from an invariant on a register the branch commutes with.\<close>

lemma dist_inv_branch_le:
  assumes [register]: \<open>compatible Q T\<close>
  shows \<open>dist_inv Q I (T (selfbutter (ket t)) *\<^sub>V v) \<le> dist_inv Q I v\<close>
proof -
  have \<open>Q (Proj (- I)) *\<^sub>V T (selfbutter (ket t)) *\<^sub>V v = T (selfbutter (ket t)) *\<^sub>V Q (Proj (- I)) *\<^sub>V v\<close>
    by (metis cblinfun_apply_cblinfun_compose swap_registers assms)
  also have \<open>norm \<dots> \<le> norm (T (selfbutter (ket t))) * norm (Q (Proj (- I)) *\<^sub>V v)\<close>
    by (rule norm_cblinfun)
  also have \<open>norm (T (selfbutter (ket t))) = 1\<close>
    by (simp add: register_norm norm_butterfly)
  finally show ?thesis
    by (simp add: dist_inv_def)
qed

lemma dist_inv_avg_branch:
  assumes [register]: \<open>compatible T R\<close>
  shows \<open>dist_inv_avg (T;R) (\<lambda>h. ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> S h}) \<psi>
       = dist_inv_avg R (\<lambda>h. ket_invariant (S h)) (\<lambda>h. T (selfbutter (ket t)) *\<^sub>V \<psi> h)\<close>
  by (simp add: dist_inv_avg_def dist_inv_branch)

text \<open>The triangle inequality for the root of a sum of squares, over a finite sum.\<close>

lemma L2_set_sum_le:
  assumes \<open>finite J\<close>
  shows \<open>L2_set (\<lambda>t. \<Sum>j\<in>J. f t j) A \<le> (\<Sum>j\<in>J. L2_set (\<lambda>t. f t j) A)\<close>
  using assms
proof (induction J)
  case empty
  then show ?case
    by (simp add: L2_set_def)
next
  case (insert j J)
  have \<open>L2_set (\<lambda>t. \<Sum>i\<in>insert j J. f t i) A = L2_set (\<lambda>t. f t j + (\<Sum>i\<in>J. f t i)) A\<close>
    using insert by simp
  also have \<open>\<dots> \<le> L2_set (\<lambda>t. f t j) A + L2_set (\<lambda>t. \<Sum>i\<in>J. f t i) A\<close>
    by (rule L2_set_triangle_ineq)
  also have \<open>\<dots> \<le> L2_set (\<lambda>t. f t j) A + (\<Sum>i\<in>J. L2_set (\<lambda>t. f t i) A)\<close>
    using insert by simp
  finally show ?case
    using insert by simp
qed

subsection \<open>The finalized-target search\<close>

text \<open>The program runs \<open>prefix\<close>, the targets are fixed (the cut), then \<open>suffix\<close> runs and the adversary outputs
  an input. The adversary wins if the output maps into its own target set. \<open>\<beta>\<close> is the distance, at the cut and in
  the compressed oracle, from ``no database entry is a fresh hit''. Only the queries after the cut are charged.\<close>

lemma finalized_target_search:
  fixes prefix suffix :: \<open>('mem, 'x, 'y) program\<close>
    and adv_output :: \<open>'x update \<Rightarrow> 'mem update\<close>
    and initial_state
  assumes [iff]: \<open>valid_program prefix\<close> \<open>valid_program suffix\<close>
  assumes \<open>norm initial_state = 1\<close>
  assumes [register]: \<open>register adv_output\<close>
  assumes card_B: \<open>\<And>x. card (B x) \<le> k\<close>
  defines \<open>cut \<equiv> exec_program_with query' (lift_program Fst prefix) ((initial_state \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty)\<close>
  defines \<open>\<beta> \<equiv> dist_inv Snd (ket_invariant (no_fresh_hit' B)) cut\<close>
  shows \<open>(\<Sum>h\<in>UNIV. \<Sum>x|h x \<in> B x. measurement_probability adv_output (exec_program h (prefix @ suffix) initial_state) x) / CARD('x \<Rightarrow> 'y)
                 \<le> (\<beta> + (5 * (real (query_count suffix) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close>
proof -
  define program where \<open>program = prefix @ suffix\<close>
  have [iff]: \<open>valid_program program\<close>
    by (simp add: program_def valid_program_append)
  note [[simproc del: Laws_Quantum.compatibility_warn]]

  text \<open>In this game based proof, we consider three different quantum memory models:

\<^item> The one from the statement of the lemma, where the overall quantum state lives in \<^typ>\<open>'mem\<close>,
  and the adversary output register is described by \<^term>\<open>adv_output\<close>, and the initial state
  in \<^term>\<open>initial_state\<close>. The program \<^term>\<open>program\<close> assumes this memory model.
\<^item> The "extra output" (short XO) memory model, where there is an extra auxiliary register \<open>aux\<close> of type \<^typ>\<open>'y\<close>.
  The type of the memory is then \<^typ>\<open>'mem \<times> 'y\<close>. (I.e., the extra register is in addition to the content of \<^typ>\<open>'mem\<close>.)
\<^item> The "compressed oracle" (short CO) memory model, where additionally to XO, we have an oracle register
  that can holds the content of the compressed oracle (or the standard oracle).\<close>


  text \<open>Since the register \<^term>\<open>adv_output :: _ \<Rightarrow> ('mem ell2 \<Rightarrow>\<^sub>C\<^sub>L 'mem ell2)\<close> is defined w.r.t. a specific memory,
    we define convenience definitions for the same register as it would be accessed in the other memories:\<close>

  define adv_output_in_xo :: \<open>'x update \<Rightarrow> ('mem\<times>'y) update\<close> where \<open>adv_output_in_xo = Fst o adv_output\<close>
  define adv_output_in_co :: \<open>'x update \<Rightarrow> (('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) update\<close> where \<open>adv_output_in_co = Fst o adv_output_in_xo\<close>

  text \<open>Analogously, we defined the \<open>aux\<close>-register and the oracle register in the applicable memories:\<close>

  define aux_in_xo :: \<open>'y update \<Rightarrow> ('mem\<times>'y) update\<close> where \<open>aux_in_xo = Snd\<close>
  define aux_in_co :: \<open>'y update \<Rightarrow> (('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) update\<close> where \<open>aux_in_co = Fst o aux_in_xo\<close>
  define oracle_in_co :: \<open>('x\<rightharpoonup>'y) update \<Rightarrow> (('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) update\<close> where \<open>oracle_in_co = Snd\<close>
  define aao_in_co where \<open>aao_in_co = (adv_output_in_co; (aux_in_co; oracle_in_co))\<close>
    \<comment> \<open>Abbreviation since we use this combination often.\<close>

  have [register]: \<open>compatible aux_in_co oracle_in_co\<close>
    by (simp add: adv_output_in_co_def aux_in_co_def oracle_in_co_def adv_output_in_xo_def aux_in_xo_def)
  have [register]: \<open>compatible adv_output_in_xo aux_in_xo\<close>
    by (simp add: adv_output_in_xo_def aux_in_xo_def)
  have [register]: \<open>compatible adv_output_in_co aux_in_co\<close>
    by (simp add: adv_output_in_co_def aux_in_co_def)
  have [register]: \<open>compatible adv_output_in_co oracle_in_co\<close>
    by (simp add: adv_output_in_co_def oracle_in_co_def)
  have [register]: \<open>compatible aux_in_xo Fst\<close>
    by (simp add: aux_in_xo_def)
  have [register]: \<open>compatible aux_in_co (Fst o Fst)\<close>
    by (simp add: aux_in_co_def)
  have [register]: \<open>compatible aux_in_co Snd\<close>
    by (simp add: aux_in_co_def)
  have [register]: \<open>register aao_in_co\<close>
    by (simp add: aao_in_co_def)

  text \<open>The initial states in XO/CO are like the original initial state, but with
   \<^term>\<open>ket 0\<close> in \<open>aux\<close> and \<^term>\<open>ket Map.empty\<close> (the fully undefined function) in the oracle register.\<close>

  define initial_state_in_xo where \<open>initial_state_in_xo = initial_state \<otimes>\<^sub>s ket (0 :: 'y)\<close>
  define initial_state_in_co :: \<open>(('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) ell2\<close> where \<open>initial_state_in_co = initial_state_in_xo \<otimes>\<^sub>s ket Map.empty\<close>

  text \<open>We define an extended program \<open>ext_program\<close> that executes \<^term>\<open>program\<close>, followed by one additional query to the oracle.
    Input register is the adversary output register. Output register is the additional register \<open>aux\<close>.
    Hence \<open>ext_program\<close> is only meaningful in the models XO and CO. (Our definition is for XO.)\<close>

  define ext_program where \<open>ext_program = lift_program Fst program @ [QueryStep adv_output_in_xo aux_in_xo]\<close>
  have [iff]: \<open>valid_program ext_program\<close>
    by (auto intro!: valid_program_lift simp add: valid_program_append adv_output_in_xo_def aux_in_xo_def ext_program_def)

  text \<open>We define the final states of the programs \<^term>\<open>program\<close> and \<^term>\<open>ext_program\<close>, in the original model, and in XO, and CO.\<close>
  define final :: \<open>('x \<Rightarrow> 'y) \<Rightarrow> 'mem ell2\<close> where \<open>final h = exec_program h program initial_state\<close> for h
  define xo_ext_final :: \<open>('x \<Rightarrow> 'y) \<Rightarrow> ('mem\<times>'y) ell2\<close> where \<open>xo_ext_final h = exec_program h ext_program initial_state_in_xo\<close> for h
  define xo_final :: \<open>('x \<Rightarrow> 'y) \<Rightarrow> ('mem\<times>'y) ell2\<close> where \<open>xo_final h = exec_program h (lift_program Fst program) initial_state_in_xo\<close> for h
  define co_ext_final :: \<open>(('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) ell2\<close> where \<open>co_ext_final = exec_program_with query' ext_program initial_state_in_co\<close>
  define co_final :: \<open>(('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) ell2\<close> where \<open>co_final = exec_program_with query' (lift_program Fst program) initial_state_in_co\<close>

  have [simp]: \<open>norm initial_state_in_xo = 1\<close>
    by (simp add: initial_state_in_xo_def norm_tensor_ell2 assms)
  have norm_initial_state_in_co[simp]: \<open>norm initial_state_in_co = 1\<close>
    by (simp add: initial_state_in_co_def norm_tensor_ell2)

  have norm_co_final[simp]: \<open>norm co_final \<le> 1\<close>
    unfolding co_final_def
    using norm_exec_program_with valid_program_lift \<open>valid_program program\<close>
      norm_query' register_Fst norm_initial_state_in_co
    by smt

  text \<open>We derive the relationships between the various final states:\<close>

  have co_ext_final_prefinal: \<open>co_ext_final = aao_in_co query' *\<^sub>V co_final\<close>
    by (simp add: co_ext_final_def ext_program_def exec_program_with_append aao_in_co_def
        flip: initial_state_in_co_def co_final_def adv_output_in_co_def aux_in_co_def oracle_in_co_def)

  have xo_final_final: \<open>xo_final h = final h \<otimes>\<^sub>s ket 0\<close> for h
    by (simp add: xo_final_def final_def initial_state_in_xo_def exec_lift_program_Fst)

  have xo_ext_final_xo_final: \<open>xo_ext_final h = (adv_output_in_xo;aux_in_xo) (function_oracle h) *\<^sub>V xo_final h\<close> for h
    by (simp add: xo_ext_final_def xo_final_def ext_program_def exec_program_def)

  text \<open>After executing \<^term>\<open>program\<close> (in XO), the \<open>aux\<close>-register is in state \<^term>\<open>ket 0\<close>:\<close>
  have xo_final_has_y0: \<open>dist_inv_avg (adv_output_in_xo;aux_in_xo) (\<lambda>_. ket_invariant {(x,y). y = 0}) xo_final = 0\<close>
  proof -
    have \<open>dist_inv_avg aux_in_xo (\<lambda>_::'x\<Rightarrow>'y. ket_invariant {0}) xo_final
        \<le> dist_inv_avg aux_in_xo (\<lambda>_::'x\<Rightarrow>'y. ket_invariant {0}) (\<lambda>h. initial_state_in_xo)\<close>
      unfolding xo_final_def
      apply (subst dist_inv_avg_exec_compatible)
      using dist_inv_avg_exec_compatible
      by auto
    also have \<open>\<dots> = 0\<close>
      by (auto intro!: tensor_ell2_in_tensor_ccsubspace ket_in_ket_invariantI
          simp add: initial_state_in_xo_def dist_inv_0_iff distance_from_inv_avg0I aux_in_xo_def lift_Snd_inv)
    finally have \<open>dist_inv_avg aux_in_xo (\<lambda>_. ket_invariant {0}) xo_final = 0\<close>
      by (smt (verit, ccfv_SIG) dist_inv_avg_pos)
    then show ?thesis
      apply (rewrite at \<open>{(x, y). y = 0}\<close> to \<open>UNIV \<times> {0}\<close> DEADID.rel_mono_strong, blast)
      apply (subst dist_inv_avg_register_rewrite)
      by (simp_all add: lift_inv_prod)
  qed

  text \<open>Same as @{thm [source] xo_final_has_y0}, but in CO:\<close>
  have co_final_has_y0: \<open>dist_inv aao_in_co (ket_invariant {(x,y,D). y = 0}) co_final = 0\<close>
  proof -
    have \<open>dist_inv aux_in_co (ket_invariant {0}) co_final
       \<le> dist_inv aux_in_co (ket_invariant {0}) initial_state_in_co\<close>
      unfolding co_final_def
      apply (rule dist_inv_exec'_compatible)
      by simp_all
    also have \<open>\<dots> = 0\<close>
      by (auto intro!: tensor_ell2_in_tensor_ccsubspace ket_in_ket_invariantI
          simp add: initial_state_in_co_def initial_state_in_xo_def dist_inv_0_iff
          aux_in_co_def aux_in_xo_def lift_Fst_inv lift_Snd_inv lift_invariant_comp)
    finally have \<open>dist_inv aux_in_co (ket_invariant {0}) co_final = 0\<close>
      by (smt (verit, best) dist_inv_pos)
    then show ?thesis
      apply (rewrite at \<open>{(x, y, D). y = 0}\<close> to \<open>UNIV \<times> {0} \<times> UNIV\<close> DEADID.rel_mono_strong, blast)
      apply (subst dist_inv_register_rewrite)
      by (simp_all add: lift_inv_prod aao_in_co_def)
  qed

  define q where \<open>q = query_count suffix\<close>
  text \<open>The following term occurs a lot (it's how much the \<^term>\<open>no_hit\<close> invariant is preserved after running \<^term>\<open>ext_program\<close>).
    So we abbreviate it as \<open>d\<close>.\<close>
  define d :: real where \<open>d = \<beta> + (5 * (q+1) * sqrt k + 6) / sqrt N\<close>

  have [iff]: \<open>\<beta> \<ge> 0\<close>
    by (simp add: \<beta>_def)
  have [iff]: \<open>d \<ge> 0\<close>
    by (simp add: d_def)
  have norm_cut: \<open>norm cut \<le> 1\<close>
    unfolding cut_def
    using norm_exec_program_with valid_program_lift \<open>valid_program prefix\<close>
      norm_query' register_Fst norm_initial_state_in_co
    by (smt (verit) initial_state_in_co_def initial_state_in_xo_def)
  have ext_split: \<open>co_ext_final = exec_program_with query' (lift_program Fst suffix @ [QueryStep adv_output_in_xo aux_in_xo]) cut\<close>
    by (simp add: co_ext_final_def ext_program_def cut_def program_def lift_program_append exec_program_with_append
        initial_state_in_co_def initial_state_in_xo_def)

  have \<open>dist_inv oracle_in_co (ket_invariant (no_fresh_hit' B)) co_ext_final \<le> \<beta> + 5 * (q+1) * sqrt k / sqrt N * norm cut\<close>
      \<comment> \<open>In CO-execution, before the adversary's final query: the distance at the cut, plus the loss of each later query.\<close>
  proof (unfold ext_split \<beta>_def oracle_in_co_def, rule dist_inv_induct_from[where g=\<open>\<lambda>_. 5 * sqrt k / sqrt N\<close>])
    show \<open>compatible Snd Fst\<close>
      by simp
    show \<open>valid_program (lift_program Fst suffix @ [QueryStep adv_output_in_xo aux_in_xo])\<close>
      by (auto intro!: valid_program_lift simp add: valid_program_append adv_output_in_xo_def aux_in_xo_def)
    show \<open>preserves ((Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) query') (lift_invariant Snd (ket_invariant (no_fresh_hit' B)))
        (lift_invariant Snd (ket_invariant (no_fresh_hit' B))) (5 * sqrt k / sqrt N)\<close> if [register]: \<open>compatible X_in_xo Y_in_xo\<close> for X_in_xo Y_in_xo
    proof -
      from preserves_no_fresh_hit'[of B k, OF card_B]
      have \<open>preserves ((Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) query')
            (lift_invariant (Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) (ket_invariant (no_fresh_hit B)))
            (lift_invariant (Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) (ket_invariant (no_fresh_hit B)))
            (5 * sqrt k / sqrt (real N))\<close>
        unfolding N_def
        apply (rule preserves_lift_invariant[THEN iffD2, rotated])
        by simp
      moreover have \<open>lift_invariant (Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) (ket_invariant (no_fresh_hit B))
                   = lift_invariant Snd (ket_invariant (no_fresh_hit' B))\<close>
        by (simp add: no_fresh_hit_no_fresh_hit' lift_inv_prod)
      ultimately show ?thesis
        by simp
    qed
    show \<open>norm query' \<le> 1\<close>
      by simp
    show \<open>(\<Sum>i<query_count (lift_program Fst suffix @ [QueryStep adv_output_in_xo aux_in_xo]). 5 * sqrt k / sqrt N) \<le> 5 * (q+1) * sqrt k / sqrt N\<close>
    proof -
      have \<open>query_count (lift_program Fst suffix @ [QueryStep adv_output_in_xo aux_in_xo]) = q + 1\<close>
        by (simp add: q_def)
      then show ?thesis
        apply (simp only: sum_constant card_lessThan)
        by (simp add: algebra_simps)
    qed
    show \<open>5 * sqrt k / sqrt N \<ge> 0\<close> for i :: nat
      by simp
  qed
  then have \<open>dist_inv oracle_in_co (ket_invariant (no_fresh_hit' B)) co_ext_final \<le> \<beta> + 5 * (q+1) * sqrt k / sqrt N\<close>
    apply (rule order_trans)
    using mult_left_le[OF norm_cut, of \<open>5 * (q+1) * sqrt k / sqrt N\<close>] by simp

  then have dist_zero: \<open>dist_inv aao_in_co (ket_invariant (no_fresh_hit B)) co_ext_final \<le> \<beta> + 5 * (q+1) * sqrt k / sqrt N\<close>
      \<comment> \<open>Same thing, but expressed w.r.t. different register\<close>
    apply (rule le_back_subst)
    apply (rule dist_inv_register_rewrite)
    by (auto intro!: simp: aao_in_co_def no_fresh_hit_no_fresh_hit' lift_inv_prod)

  have dist_Dxy: \<open>dist_inv aao_in_co (ket_invariant {(x,y,D). D x = Some y}) co_ext_final \<le> 6 / sqrt N\<close> (is \<open>?lhs \<le> _\<close>)
    unfolding co_ext_final_prefinal
    apply (rule dist_inv_leq_if_preserves[THEN order_trans])
       apply (subst preserves_lift_invariant)
        apply (auto intro!: preserves_ket_query'_output_simple simp: register_norm)[4]
    using norm_co_final
    by (simp add: N_def co_final_has_y0 field_class.field_divide_inverse)

  have \<open>dist_inv aao_in_co
          (ket_invariant {(x, y, D::'x \<rightharpoonup> 'y). (\<forall>x'. D x' \<notin> Some ` B x') \<and> D x = Some y}) co_ext_final \<le> d\<close> (is \<open>?lhs \<le> d\<close>)
    \<comment> \<open>In CO-execution, after the adversary's final query, the oracle register has no 0 in its range,
        and the aux register contains the output of the oracle function evaluated on the adversary output register.\<close>
  proof -
    have \<open>?lhs = dist_inv aao_in_co (ket_invariant (no_fresh_hit B) \<sqinter> ket_invariant {(x, y, D). D x = Some y}) co_ext_final\<close>
      apply (rule arg_cong3[where f=dist_inv])
      by (auto intro!: simp: no_fresh_hit_def ket_invariant_inter)
    also have \<open>\<dots> \<le> sqrt ((dist_inv aao_in_co (ket_invariant (no_fresh_hit B)) co_ext_final)\<^sup>2
                        + (dist_inv aao_in_co (ket_invariant {(x, y, D). D x = Some y}) co_ext_final)\<^sup>2)\<close>
      apply (rule dist_inv_intersect)
      by auto
    also have \<open>\<dots> \<le> sqrt ((\<beta> + 5 * (q+1) * sqrt k / sqrt N)\<^sup>2 + (6 / sqrt N)\<^sup>2)\<close>
      apply (rule real_sqrt_le_mono)
      apply (rule add_mono)
      using dist_zero dist_Dxy
      by (auto intro!: power_mono)
    also have \<open>\<dots> \<le> \<beta> + 5 * (q+1) * sqrt k / sqrt N + 6 / sqrt N\<close>
      by (rule sqrt_sum_squares_le_sum) auto
    also have \<open>\<dots> = d\<close>
      by (simp add: d_def add_divide_distrib)
    finally show ?thesis
      by simp
  qed
  then have \<open>dist_inv aao_in_co (ket_invariant {(x, y, D::'x \<rightharpoonup> 'y). y \<notin> B x}) co_ext_final \<le> d\<close>
    \<comment> \<open>In CO-execution, after the adversary's final query, the adversary output register is not 0.\<close>
    apply (rule le_back_subst_le)
    apply (rule dist_inv_mono)
    by (auto intro!: ranI)
  then have \<open>dist_inv (adv_output_in_co; aux_in_co) (ket_invariant {(x, y). y \<notin> B x}) co_ext_final \<le> d\<close>
    \<comment> \<open>As before, but with respect to a different register (without the oracle register that doesn't exist in XO).\<close>
    apply (rule le_back_subst)
    apply (rule dist_inv_register_rewrite)
      apply (simp, simp)
    apply (rewrite at \<open>{(x, y, D). y \<notin> B x}\<close> 
        to \<open>(\<lambda>((a,b),c). (a,b,c)) ` ({(x, y) | x y. y \<notin> B x} \<times> UNIV)\<close> DEADID.rel_mono_strong)
     apply force
    by (simp add: ket_invariant_image_assoc pair_o_assoc pair_o_assoc[unfolded o_def] lift_inv_prod aao_in_co_def
        flip: lift_invariant_comp[unfolded o_def, THEN fun_cong])
  then have \<open>dist_inv_avg (adv_output_in_xo; aux_in_xo) (\<lambda>h. ket_invariant {(x, y). y \<notin> B x}) xo_ext_final \<le> d\<close>
    \<comment> \<open>In XO-execution, after the adversary's final query, the auxiliary register is not 0.\<close>
    apply (rule le_back_subst)
    unfolding co_ext_final_def xo_ext_final_def
    apply (rewrite at \<open>(adv_output_in_co;aux_in_co)\<close> to \<open>Fst o (adv_output_in_xo;aux_in_xo)\<close> DEADID.rel_mono_strong)
     apply (simp add: adv_output_in_co_def aux_in_co_def register_comp_pair) 
    by (simp add: initial_state_in_co_def dist_inv_exec_query'_exec_fixed)
  then have \<open>dist_inv_avg (adv_output_in_xo; aux_in_xo)
          (\<lambda>h. ket_invariant {(x, y). y + h x \<notin> B x}) xo_final \<le> d\<close>
    \<comment> \<open>In XO-execution, before the adversary's final query, \<^term>\<open>y + h x \<notin> S\<close>.\<close>
    apply (rule le_back_subst_le)
    unfolding xo_ext_final_xo_final[abs_def]
    apply (subst dist_inv_avg_apply_iff)
    by (auto intro!: ext dist_inv_avg_mono simp: function_oracle_ket_invariant) (simp add: add.assoc)
  then have *: \<open>dist_inv_avg (adv_output_in_xo; aux_in_xo)
          (\<lambda>h. ket_invariant {(x, y). h x \<notin> B x}) xo_final \<le> d\<close>
    \<comment> \<open>In XO-execution, before the adversary's final query, \<^term>\<open>h x \<notin> S\<close>.\<close>
    apply (rule le_back_subst_le)
    apply (rule ord_le_eq_trans)
     apply (rule dist_inv_avg_mono[where I=\<open>\<lambda>h. ket_invariant {(x, y). y + h x \<notin> B x} \<sqinter> ket_invariant {(x,y). y=0}\<close>])
      apply (auto simp: ket_invariant_inter)[2]
    apply (rule dist_inv_avg_intersect)
       apply simp_all[2]
    by (fact xo_final_has_y0)
  then have \<open>dist_inv_avg adv_output_in_xo
          (\<lambda>h. ket_invariant {x. h x \<notin> B x}) xo_final \<le> d\<close>
    apply (subst dist_inv_avg_register_rewrite[where R=\<open>(adv_output_in_xo; aux_in_xo)\<close> and J=\<open>\<lambda>h. ket_invariant {(x, y). h x \<notin> B x}\<close>])
      apply (simp, simp)
    apply (rewrite at \<open>{(x, y). h x \<notin> B x}\<close> in for (h) to \<open>{x. h x \<notin> B x} \<times> UNIV\<close> DEADID.rel_mono_strong)
     apply fastforce
    by (simp add: lift_inv_prod)
  then have \<open>dist_inv_avg adv_output (\<lambda>h. ket_invariant {x. h x \<notin> B x}) final \<le> d\<close>
    by (simp add: xo_final_final[abs_def] adv_output_in_xo_def dist_inv_avg_Fst_tensor)
  then have \<open>(\<Sum>h\<in>UNIV. \<Sum>x|h x \<in> B x. measurement_probability adv_output (final h) x) / CARD('x \<Rightarrow> 'y) \<le> d\<^sup>2\<close>
    apply (subst dist_inv_avg_measurement_probability)
     apply simp
    apply (rewrite at \<open>- {x. h x \<in> B x}\<close> in \<open>\<lambda>h. \<hole>\<close> to \<open>{x. h x \<notin> B x}\<close> DEADID.rel_mono_strong)
     apply blast
    by auto
  then show ?thesis
    by (simp add: final_def q_def d_def program_def) (simp add: add.commute)
qed


end (* context compressed_oracle *)

end
