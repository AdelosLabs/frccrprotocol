theory Stopped_Target
  imports Finalized_Target
begin

text \<open>The finalized-target search when the cut happens at a time the run itself decides.
  A register \<open>T\<close> records the cut. In branch \<open>t\<close> the cut is after \<open>cut_at t\<close> steps,
  and nothing after that point disturbs the record.\<close>

fun step_keeps :: \<open>('t update \<Rightarrow> 'mem update) \<Rightarrow> 't \<Rightarrow> ('mem,'x,'y::ab_group_add) program_step \<Rightarrow> bool\<close> where
  \<open>step_keeps T t (ProgramStep U) \<longleftrightarrow> U o\<^sub>C\<^sub>L T (selfbutter (ket t)) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L U\<close>
| \<open>step_keeps T t (QueryStep X Y) \<longleftrightarrow> compatible X Y \<and> compatible X T \<and> compatible Y T\<close>

lemma commute_apply:
  assumes \<open>A o\<^sub>C\<^sub>L B = B o\<^sub>C\<^sub>L A\<close>
  shows \<open>A *\<^sub>V (B *\<^sub>V x) = B *\<^sub>V (A *\<^sub>V x)\<close>
  by (metis assms cblinfun_apply_cblinfun_compose)

lemma exec_step_keeps:
  assumes [register]: \<open>register T\<close>
  assumes keep: \<open>step_keeps T t step\<close>
  shows \<open>exec_program_step_with Q (lift_program_step Fst step) (Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V \<phi>)
       = Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V exec_program_step_with Q (lift_program_step Fst step) \<phi>\<close>
proof (cases step)
  case (ProgramStep U)
  with keep have eq: \<open>U o\<^sub>C\<^sub>L T (selfbutter (ket t)) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L U\<close>
    by simp
  have \<open>Fst (Fst U) o\<^sub>C\<^sub>L Fst (Fst (T (selfbutter (ket t)))) = Fst (Fst (T (selfbutter (ket t)))) o\<^sub>C\<^sub>L Fst (Fst U)\<close>
    by (simp only: register_mult[OF register_Fst] eq)
  then show ?thesis
    by (simp only: ProgramStep lift_program_step.simps exec_program_step_with.simps) (erule commute_apply)
next
  case (QueryStep X Y)
  with keep have [register]: \<open>compatible X Y\<close> \<open>compatible X T\<close> \<open>compatible Y T\<close>
    by simp_all
  have c: \<open>compatible (Fst \<circ> (Fst \<circ> X);(Fst \<circ> (Fst \<circ> Y);Snd)) (Fst \<circ> (Fst \<circ> T))\<close>
    by simp
  have \<open>(Fst \<circ> (Fst \<circ> X);(Fst \<circ> (Fst \<circ> Y);Snd)) Q o\<^sub>C\<^sub>L Fst (Fst (T (selfbutter (ket t))))
      = Fst (Fst (T (selfbutter (ket t)))) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> X);(Fst \<circ> (Fst \<circ> Y);Snd)) Q\<close>
    using swap_registers[OF c, of Q \<open>selfbutter (ket t)\<close>] by (simp only: comp_apply)
  then show ?thesis
    by (simp only: QueryStep lift_program_step.simps exec_program_step_with.simps) (erule commute_apply)
qed

lemma query_count_as_sum:
  \<open>(\<Sum>j<length p. if is_QueryStep (p!j) then 1 else 0 :: real) = real (query_count p)\<close>
proof (induction p)
  case Nil
  then show ?case
    by simp
next
  case (Cons s p)
  then show ?case
    by (cases s) (simp_all add: sum.lessThan_Suc_shift query_count_def del: sum.lessThan_Suc)
qed


context compressed_oracle begin

lemma sum_pairs_by_snd:
  fixes f :: \<open>'a::finite \<times> 'b::finite \<Rightarrow> real\<close>
  shows \<open>(\<Sum>xt\<in>{(x,t). P x t}. f xt) = (\<Sum>t\<in>UNIV. \<Sum>x\<in>{x. P x t}. f (x,t))\<close>
proof -
  have \<open>{(x,t). P x t} = prod.swap ` (SIGMA t:UNIV. {x. P x t})\<close>
    by force
  then have \<open>(\<Sum>xt\<in>{(x,t). P x t}. f xt) = (\<Sum>tx\<in>(SIGMA t:UNIV. {x. P x t}). f (prod.swap tx))\<close>
    by (simp add: sum.reindex inj_on_def)
  also have \<open>\<dots> = (\<Sum>(t,x)\<in>(SIGMA t:UNIV. {x. P x t}). f (x,t))\<close>
    by (rule sum.cong) (auto simp: case_prod_beta)
  also have \<open>\<dots> = (\<Sum>t\<in>UNIV. \<Sum>x\<in>{x. P x t}. f (x,t))\<close>
    by (rule sum.Sigma[symmetric]) auto
  finally show ?thesis .
qed

lemma dist_inv_avg_branch_le:
  assumes [register]: \<open>compatible Q T\<close>
  shows \<open>dist_inv_avg Q I (\<lambda>h. T (selfbutter (ket t)) *\<^sub>V \<psi> h) \<le> dist_inv_avg Q I \<psi>\<close>
  unfolding dist_inv_avg_def
  by (intro real_sqrt_le_mono divide_right_mono sum_mono power_mono dist_inv_branch_le) auto

lemma sum_from:
  fixes n c :: nat
  shows \<open>(\<Sum>j<n - c. F (c + j)) = (\<Sum>i<n. if c \<le> i then F i else (0::real))\<close>
proof (induction n)
  case 0
  then show ?case
    by simp
next
  case (Suc n)
  show ?case
  proof (cases \<open>c \<le> n\<close>)
    case True
    then have \<open>Suc n - c = Suc (n - c)\<close>
      by simp
    with True Suc.IH show ?thesis
      by simp
  next
    case False
    have \<open>(\<Sum>i<Suc n. if c \<le> i then F i else 0) = 0\<close>
      by (rule sum.neutral) (use False in auto)
    with False show ?thesis
      by simp
  qed
qed

lemma stopped_target_search:
  fixes program :: \<open>('mem, 'x, 'y) program\<close>
    and adv_output :: \<open>'x update \<Rightarrow> 'mem update\<close>
    and T :: \<open>'t::finite update \<Rightarrow> 'mem update\<close>
    and cut_at :: \<open>'t \<Rightarrow> nat\<close>
    and B :: \<open>'t \<Rightarrow> 'x \<Rightarrow> 'y set\<close>
    and initial_state
  assumes [iff]: \<open>valid_program program\<close>
  assumes \<open>norm initial_state = 1\<close>
  assumes [register]: \<open>compatible adv_output T\<close>
  assumes card_B: \<open>\<And>t x. card (B t x) \<le> k\<close>
  assumes cut_le: \<open>\<And>t. cut_at t \<le> length program\<close>
  assumes keeps: \<open>\<And>t j. cut_at t \<le> j \<Longrightarrow> j < length program \<Longrightarrow> step_keeps T t (program ! j)\<close>
  defines \<open>cut \<equiv> \<lambda>t. Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V exec_program_with query' (lift_program Fst (take (cut_at t) program))
                      ((initial_state \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty)\<close>
  defines \<open>\<beta> \<equiv> L2_set (\<lambda>t. dist_inv Snd (ket_invariant (no_fresh_hit' (B t))) (cut t)) UNIV\<close>
  shows \<open>(\<Sum>h\<in>UNIV. \<Sum>xt\<in>{(x,t). h x \<in> B t x}. measurement_probability (adv_output;T) (exec_program h program initial_state) xt) / CARD('x \<Rightarrow> 'y)
                 \<le> (\<beta> + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close>
proof -
  have [register]: \<open>register adv_output\<close> \<open>register T\<close> \<open>compatible T adv_output\<close>
    using assms(3) compatible_register1 compatible_register2 compatible_sym by blast+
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


  define Txo :: \<open>'t update \<Rightarrow> ('mem\<times>'y) update\<close> where \<open>Txo = Fst o T\<close>
  define Tco :: \<open>'t update \<Rightarrow> (('mem\<times>'y) \<times> ('x\<rightharpoonup>'y)) update\<close> where \<open>Tco = Fst o Txo\<close>
  define P where \<open>P t = Txo (selfbutter (ket t))\<close> for t
  define Pc where \<open>Pc t = Tco (selfbutter (ket t))\<close> for t
  have Pc_eq: \<open>Pc t = Fst (Fst (T (selfbutter (ket t))))\<close> for t
    by (simp add: Pc_def Tco_def Txo_def)
  have [register]: \<open>compatible Txo adv_output_in_xo\<close> \<open>compatible Txo aux_in_xo\<close>
    by (simp_all add: Txo_def adv_output_in_xo_def aux_in_xo_def)
  have [register]: \<open>compatible Txo (adv_output_in_xo;aux_in_xo)\<close>
    by simp
  have [register]: \<open>compatible Tco adv_output_in_co\<close> \<open>compatible Tco aux_in_co\<close> \<open>compatible Tco oracle_in_co\<close>
    by (simp_all add: Tco_def adv_output_in_co_def aux_in_co_def oracle_in_co_def)
  have [register]: \<open>compatible Tco (adv_output_in_co;aux_in_co)\<close>
    by simp
  have [register]: \<open>compatible Tco aao_in_co\<close>
    by (simp add: aao_in_co_def)

  text \<open>Step 1: the success probability splits by branch, and in each branch it is bounded by a distance in CO.\<close>

  define D where \<open>D t = dist_inv aao_in_co (ket_invariant {(x,y,D). y \<notin> B t x}) (Pc t *\<^sub>V co_ext_final)\<close> for t

  have branch_prob: \<open>(\<Sum>h\<in>UNIV. \<Sum>x|h x \<in> B t x. measurement_probability adv_output (T (selfbutter (ket t)) *\<^sub>V final h) x) / CARD('x \<Rightarrow> 'y)
      \<le> (D t)\<^sup>2\<close> for t
  proof -
    have \<open>D t = dist_inv (adv_output_in_co;aux_in_co) (ket_invariant {(x,y). y \<notin> B t x}) (Pc t *\<^sub>V co_ext_final)\<close>
      unfolding D_def
      apply (rule dist_inv_register_rewrite)
        apply (simp, simp)
      apply (rewrite at \<open>{(x, y, D). y \<notin> B t x}\<close>
          to \<open>(\<lambda>((a,b),c). (a,b,c)) ` ({(x, y) | x y. y \<notin> B t x} \<times> UNIV)\<close> DEADID.rel_mono_strong)
       apply force
      by (simp add: ket_invariant_image_assoc pair_o_assoc pair_o_assoc[unfolded o_def] lift_inv_prod aao_in_co_def
          flip: lift_invariant_comp[unfolded o_def, THEN fun_cong])
    also have \<open>\<dots> = dist_inv (Tco;(adv_output_in_co;aux_in_co)) (ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> {(x,y). y \<notin> B t x}}) co_ext_final\<close>
      using dist_inv_branch[where T=Tco and R=\<open>(adv_output_in_co;aux_in_co)\<close> and t=t
          and S=\<open>{(x,y). y \<notin> B t x}\<close> and \<psi>=co_ext_final] by (simp add: Pc_def)
    also have \<open>(Tco;(adv_output_in_co;aux_in_co)) = Fst o (Txo;(adv_output_in_xo;aux_in_xo))\<close>
      by (simp add: Tco_def adv_output_in_co_def aux_in_co_def register_comp_pair)
    also have \<open>dist_inv (Fst o (Txo;(adv_output_in_xo;aux_in_xo))) (ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> {(x,y). y \<notin> B t x}}) co_ext_final
        = dist_inv_avg (Txo;(adv_output_in_xo;aux_in_xo)) (\<lambda>_. ket_invariant {(t',d). t' = t \<longrightarrow> d \<in> {(x,y). y \<notin> B t x}}) xo_ext_final\<close>
      unfolding co_ext_final_def xo_ext_final_def
      by (simp add: initial_state_in_co_def dist_inv_exec_query'_exec_fixed)
    also have \<open>\<dots> = dist_inv_avg (adv_output_in_xo;aux_in_xo) (\<lambda>_. ket_invariant {(x,y). y \<notin> B t x}) (\<lambda>h. P t *\<^sub>V xo_ext_final h)\<close>
      using dist_inv_avg_branch[of Txo \<open>(adv_output_in_xo;aux_in_xo)\<close> t \<open>\<lambda>_. {(x,y). y \<notin> B t x}\<close>] by (simp add: P_def)
    finally have Dt: \<open>dist_inv_avg (adv_output_in_xo;aux_in_xo) (\<lambda>h. ket_invariant {(x,y). y \<notin> B t x}) (\<lambda>h. P t *\<^sub>V xo_ext_final h) \<le> D t\<close>
      by simp

    have swap: \<open>P t *\<^sub>V xo_ext_final h = (adv_output_in_xo;aux_in_xo) (function_oracle h) *\<^sub>V (P t *\<^sub>V xo_final h)\<close> for h
      unfolding xo_ext_final_xo_final P_def
      by (rule commute_apply, rule swap_registers) simp

    have y0: \<open>dist_inv_avg (adv_output_in_xo;aux_in_xo) (\<lambda>_. ket_invariant {(x,y). y = 0}) (\<lambda>h. P t *\<^sub>V xo_final h) = 0\<close>
    proof -
      have \<open>compatible (adv_output_in_xo;aux_in_xo) Txo\<close>
        by (rule compatible_sym) simp
      then have \<open>dist_inv_avg (adv_output_in_xo;aux_in_xo) (\<lambda>_. ket_invariant {(x,y). y = 0}) (\<lambda>h. P t *\<^sub>V xo_final h)
          \<le> dist_inv_avg (adv_output_in_xo;aux_in_xo) (\<lambda>_. ket_invariant {(x,y). y = 0}) xo_final\<close>
        unfolding P_def by (rule dist_inv_avg_branch_le)
      then show ?thesis
        using xo_final_has_y0 by (smt (verit) dist_inv_avg_pos)
    qed

    from Dt have \<open>dist_inv_avg (adv_output_in_xo; aux_in_xo)
          (\<lambda>h. ket_invariant {(x, y). y + h x \<notin> B t x}) (\<lambda>h. P t *\<^sub>V xo_final h) \<le> D t\<close>
      apply (rule le_back_subst_le)
      apply (simp only: swap)
      apply (subst dist_inv_avg_apply_iff)
      by (auto intro!: ext dist_inv_avg_mono simp: function_oracle_ket_invariant) (simp add: add.assoc)
    then have \<open>dist_inv_avg (adv_output_in_xo; aux_in_xo)
          (\<lambda>h. ket_invariant {(x, y). h x \<notin> B t x}) (\<lambda>h. P t *\<^sub>V xo_final h) \<le> D t\<close>
      apply (rule le_back_subst_le)
      apply (rule ord_le_eq_trans)
       apply (rule dist_inv_avg_mono[where I=\<open>\<lambda>h. ket_invariant {(x, y). y + h x \<notin> B t x} \<sqinter> ket_invariant {(x,y). y=0}\<close>])
        apply (auto simp: ket_invariant_inter)[2]
      apply (rule dist_inv_avg_intersect)
         apply simp_all[2]
      by (fact y0)
    then have \<open>dist_inv_avg adv_output_in_xo
          (\<lambda>h. ket_invariant {x. h x \<notin> B t x}) (\<lambda>h. P t *\<^sub>V xo_final h) \<le> D t\<close>
      apply (subst dist_inv_avg_register_rewrite[where R=\<open>(adv_output_in_xo; aux_in_xo)\<close> and J=\<open>\<lambda>h. ket_invariant {(x, y). h x \<notin> B t x}\<close>])
        apply (simp, simp)
      apply (rewrite at \<open>{(x, y). h x \<notin> B t x}\<close> in for (h) to \<open>{x. h x \<notin> B t x} \<times> UNIV\<close> DEADID.rel_mono_strong)
       apply fastforce
      by (simp add: lift_inv_prod)
    moreover have \<open>(\<lambda>h. P t *\<^sub>V xo_final h) = (\<lambda>h. (T (selfbutter (ket t)) *\<^sub>V final h) \<otimes>\<^sub>s ket 0)\<close>
      by (rule ext) (simp add: P_def Txo_def xo_final_final Fst_def tensor_op_ell2)
    ultimately have \<open>dist_inv_avg adv_output (\<lambda>h. ket_invariant {x. h x \<notin> B t x}) (\<lambda>h. T (selfbutter (ket t)) *\<^sub>V final h) \<le> D t\<close>
      by (simp add: adv_output_in_xo_def dist_inv_avg_Fst_tensor)
    then show ?thesis
      apply (subst dist_inv_avg_measurement_probability)
       apply simp
      apply (rewrite at \<open>- {x. h x \<in> B t x}\<close> in \<open>\<lambda>h. \<hole>\<close> to \<open>{x. h x \<notin> B t x}\<close> DEADID.rel_mono_strong)
       apply blast
      by (auto intro!: power_mono)
  qed

  have lhs: \<open>(\<Sum>h\<in>UNIV. \<Sum>xt\<in>{(x,t). h x \<in> B t x}. measurement_probability (adv_output;T) (final h) xt) / CARD('x \<Rightarrow> 'y)
      = (\<Sum>t\<in>UNIV. (\<Sum>h\<in>UNIV. \<Sum>x|h x \<in> B t x. measurement_probability adv_output (T (selfbutter (ket t)) *\<^sub>V final h) x) / CARD('x \<Rightarrow> 'y))\<close>
  proof -
    define f where \<open>f h t = (\<Sum>x|h x \<in> B t x. measurement_probability adv_output (T (selfbutter (ket t)) *\<^sub>V final h) x)\<close> for h t
    have \<open>(\<Sum>xt\<in>{(x,t). h x \<in> B t x}. measurement_probability (adv_output;T) (final h) xt) = (\<Sum>t\<in>UNIV. f h t)\<close> for h
      unfolding f_def by (simp add: sum_pairs_by_snd measurement_probability_pair_branch)
    then have \<open>(\<Sum>h\<in>UNIV. \<Sum>xt\<in>{(x,t). h x \<in> B t x}. measurement_probability (adv_output;T) (final h) xt) = (\<Sum>h\<in>UNIV. \<Sum>t\<in>UNIV. f h t)\<close>
      by simp
    also have \<open>\<dots> = (\<Sum>t\<in>UNIV. \<Sum>h\<in>UNIV. f h t)\<close>
      by (rule sum.swap)
    finally show ?thesis
      unfolding f_def by (simp only: sum_divide_distrib)
  qed

  text \<open>Step 2: in each branch, the distance in CO is the distance at that branch's cut, plus what the later queries can add, plus the output recording.\<close>

  define g where \<open>g = 5 * sqrt k / sqrt N\<close>
  have [iff]: \<open>g \<ge> 0\<close>
    by (simp add: g_def)
  define st where \<open>st i = exec_program_with query' (take i ext_program) initial_state_in_co\<close> for i
  have len_E: \<open>length ext_program = Suc (length program)\<close>
    by (simp add: ext_program_def lift_program_def)
  have nth_E: \<open>ext_program ! j = (if j < length program then lift_program_step Fst (program ! j) else QueryStep adv_output_in_xo aux_in_xo)\<close>
    if \<open>j < length ext_program\<close> for j
    using that by (auto simp: ext_program_def lift_program_def nth_append len_E)
  have take_E: \<open>take (cut_at t) ext_program = lift_program Fst (take (cut_at t) program)\<close> for t
    using cut_le[of t] by (simp add: ext_program_def lift_program_def take_map)
  have cut_eq: \<open>cut t = Pc t *\<^sub>V st (cut_at t)\<close> for t
    by (simp add: cut_def Pc_eq st_def take_E initial_state_in_co_def initial_state_in_xo_def)

  have last_keeps: \<open>exec_program_step_with query' (QueryStep adv_output_in_xo aux_in_xo) (Pc t *\<^sub>V \<phi>)
      = Pc t *\<^sub>V exec_program_step_with query' (QueryStep adv_output_in_xo aux_in_xo) \<phi>\<close> for t \<phi>
  proof -
    have \<open>(Fst \<circ> adv_output_in_xo;(Fst \<circ> aux_in_xo;Snd)) query' o\<^sub>C\<^sub>L Tco (selfbutter (ket t))
       = Tco (selfbutter (ket t)) o\<^sub>C\<^sub>L (Fst \<circ> adv_output_in_xo;(Fst \<circ> aux_in_xo;Snd)) query'\<close>
    proof -
      have c: \<open>compatible (Fst \<circ> adv_output_in_xo;(Fst \<circ> aux_in_xo;Snd)) Tco\<close>
        using \<open>compatible Tco aao_in_co\<close>
        using compatible_sym[OF \<open>compatible Tco aao_in_co\<close>]
        by (simp only: aao_in_co_def adv_output_in_co_def aux_in_co_def oracle_in_co_def)
      show ?thesis
        by (rule swap_registers[OF c])
    qed
    then show ?thesis
      unfolding Pc_def by (simp only: exec_program_step_with.simps) (erule commute_apply)
  qed

  have keepsE: \<open>exec_program_step_with query' step (Pc t *\<^sub>V \<phi>) = Pc t *\<^sub>V exec_program_step_with query' step \<phi>\<close>
    if \<open>step \<in> set (drop (cut_at t) ext_program)\<close> for t step \<phi>
  proof -
    from that obtain i where i0: \<open>i < length (drop (cut_at t) ext_program)\<close> \<open>drop (cut_at t) ext_program ! i = step\<close>
      by (auto simp: in_set_conv_nth)
    have i: \<open>cut_at t + i < length ext_program\<close> \<open>step = ext_program ! (cut_at t + i)\<close>
      using i0 cut_le[of t] len_E by auto
    show ?thesis
    proof (cases \<open>cut_at t + i < length program\<close>)
      case True
      then have \<open>step = lift_program_step Fst (program ! (cut_at t + i))\<close>
        using i nth_E by simp
      then show ?thesis
        using exec_step_keeps[OF _ keeps[OF _ True], of t] by (simp add: Pc_eq)
    next
      case False
      then have \<open>step = QueryStep adv_output_in_xo aux_in_xo\<close>
        using i nth_E by simp
      then show ?thesis
        using last_keeps by simp
    qed
  qed

  have commuteE: \<open>Pc t *\<^sub>V exec_program_with query' p \<phi> = exec_program_with query' p (Pc t *\<^sub>V \<phi>)\<close>
    if \<open>set p \<subseteq> set (drop (cut_at t) ext_program)\<close> for t p \<phi>
    by (rule exec_program_with_commute) (use keepsE that in auto)

  have st_split: \<open>st (cut_at t + j) = exec_program_with query' (take j (drop (cut_at t) ext_program)) (st (cut_at t))\<close> for t j
    by (simp add: st_def take_add exec_program_with_append)
  have branch_state: \<open>Pc t *\<^sub>V st (cut_at t + j) = exec_program_with query' (take j (drop (cut_at t) ext_program)) (cut t)\<close> for t j
    by (simp add: st_split cut_eq commuteE set_take_subset)
  have co_ext_branch: \<open>Pc t *\<^sub>V co_ext_final = exec_program_with query' (drop (cut_at t) ext_program) (cut t)\<close> for t
  proof -
    have \<open>co_ext_final = st (cut_at t + (length ext_program - cut_at t))\<close>
      using cut_le[of t] by (simp add: st_def co_ext_final_def len_E)
    then show ?thesis
      by (simp add: branch_state)
  qed

  have [iff]: \<open>valid_program (drop c ext_program)\<close> \<open>valid_program (take c ext_program)\<close> for c
    using \<open>valid_program ext_program\<close> by (auto simp: valid_program_def list_all_iff dest: in_set_dropD in_set_takeD)

  define \<gamma> where \<open>\<gamma> t = g * (\<Sum>i<length ext_program. if cut_at t \<le> i then (if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) else 0)\<close> for t
  define \<beta>t where \<open>\<beta>t t = dist_inv Snd (ket_invariant (no_fresh_hit' (B t))) (cut t)\<close> for t
  define b where \<open>b t = 6 / sqrt N * norm (Pc t *\<^sub>V co_final)\<close> for t

  have a_bound: \<open>dist_inv Snd (ket_invariant (no_fresh_hit' (B t))) (Pc t *\<^sub>V co_ext_final) \<le> \<beta>t t + \<gamma> t\<close> for t
  proof -
    have \<open>dist_inv Snd (ket_invariant (no_fresh_hit' (B t))) (exec_program_with query' (drop (cut_at t) ext_program) (cut t))
      \<le> dist_inv Snd (ket_invariant (no_fresh_hit' (B t))) (cut t)
       + g * (\<Sum>j<length (drop (cut_at t) ext_program). if is_QueryStep (drop (cut_at t) ext_program ! j)
              then norm (exec_program_with query' (take j (drop (cut_at t) ext_program)) (cut t)) else 0)\<close>
    proof (rule dist_inv_induct_steps)
      show \<open>compatible Snd Fst\<close>
        by simp
      show \<open>valid_program (drop (cut_at t) ext_program)\<close>
        by simp
      show \<open>preserves ((Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) query') (lift_invariant Snd (ket_invariant (no_fresh_hit' (B t))))
          (lift_invariant Snd (ket_invariant (no_fresh_hit' (B t)))) g\<close> if [register]: \<open>compatible X_in_xo Y_in_xo\<close> for X_in_xo Y_in_xo
      proof -
        from preserves_no_fresh_hit'[of \<open>B t\<close> k, OF card_B]
        have \<open>preserves ((Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) query')
              (lift_invariant (Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) (ket_invariant (no_fresh_hit (B t))))
              (lift_invariant (Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) (ket_invariant (no_fresh_hit (B t))))
              (5 * sqrt k / sqrt (real N))\<close>
          unfolding N_def
          apply (rule preserves_lift_invariant[THEN iffD2, rotated])
          by simp
        moreover have \<open>lift_invariant (Fst \<circ> X_in_xo;(Fst \<circ> Y_in_xo;Snd)) (ket_invariant (no_fresh_hit (B t)))
                     = lift_invariant Snd (ket_invariant (no_fresh_hit' (B t)))\<close>
          by (simp add: no_fresh_hit_no_fresh_hit' lift_inv_prod)
        ultimately show ?thesis
          by (simp add: g_def)
      qed
      show \<open>norm query' \<le> 1\<close>
        by simp
      show \<open>g \<ge> 0\<close>
        by simp
    qed
    also have \<open>(\<Sum>j<length (drop (cut_at t) ext_program). if is_QueryStep (drop (cut_at t) ext_program ! j)
              then norm (exec_program_with query' (take j (drop (cut_at t) ext_program)) (cut t)) else 0)
      = (\<Sum>j<length ext_program - cut_at t. (\<lambda>i. if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) (cut_at t + j))\<close>
      using cut_le[of t] by (intro sum.cong) (auto simp: branch_state len_E)
    also have \<open>\<dots> = (\<Sum>i<length ext_program. if cut_at t \<le> i then (if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) else 0)\<close>
      by (rule sum_from)
    finally show ?thesis
      by (simp add: co_ext_branch \<beta>t_def \<gamma>_def)
  qed

  have y0co: \<open>dist_inv aao_in_co (ket_invariant {(x,y,D). y = 0}) (Pc t *\<^sub>V co_final) = 0\<close> for t
  proof -
    have \<open>dist_inv aao_in_co (ket_invariant {(x,y,D). y = 0}) (Pc t *\<^sub>V co_final)
        \<le> dist_inv aao_in_co (ket_invariant {(x,y,D). y = 0}) co_final\<close>
      unfolding Pc_def by (rule dist_inv_branch_le, rule compatible_sym) simp
    then show ?thesis
      using co_final_has_y0 by (smt (verit) dist_inv_pos)
  qed

  have b_bound: \<open>dist_inv aao_in_co (ket_invariant {(x,y,D). D x = Some y}) (Pc t *\<^sub>V co_ext_final) \<le> b t\<close> for t
  proof -
    have \<open>Pc t *\<^sub>V co_ext_final = aao_in_co query' *\<^sub>V (Pc t *\<^sub>V co_final)\<close>
      unfolding Pc_def co_ext_final_prefinal
      by (rule commute_apply, rule swap_registers) simp
    then show ?thesis
      unfolding b_def
      apply simp
      apply (rule dist_inv_leq_if_preserves[THEN order_trans])
         apply (subst preserves_lift_invariant)
          apply (auto intro!: preserves_ket_query'_output_simple simp: register_norm)[4]
      by (simp add: N_def y0co field_class.field_divide_inverse)
  qed

  have D_bound: \<open>D t \<le> \<beta>t t + \<gamma> t + b t\<close> for t
  proof -
    have nfh: \<open>dist_inv oracle_in_co (ket_invariant (no_fresh_hit' (B t))) (Pc t *\<^sub>V co_ext_final)
        = dist_inv aao_in_co (ket_invariant (no_fresh_hit (B t))) (Pc t *\<^sub>V co_ext_final)\<close>
      apply (rule dist_inv_register_rewrite)
      by (auto intro!: simp: aao_in_co_def no_fresh_hit_no_fresh_hit' lift_inv_prod)
    have \<open>D t \<le> dist_inv aao_in_co (ket_invariant {(x, y, D::'x \<rightharpoonup> 'y). (\<forall>x'. D x' \<notin> Some ` B t x') \<and> D x = Some y}) (Pc t *\<^sub>V co_ext_final)\<close>
      unfolding D_def
      apply (rule dist_inv_mono)
      by (auto intro!: ranI)
    also have \<open>\<dots> = dist_inv aao_in_co (ket_invariant (no_fresh_hit (B t)) \<sqinter> ket_invariant {(x, y, D). D x = Some y}) (Pc t *\<^sub>V co_ext_final)\<close>
      apply (rule arg_cong3[where f=dist_inv])
      by (auto intro!: simp: no_fresh_hit_def ket_invariant_inter)
    also have \<open>\<dots> \<le> sqrt ((dist_inv aao_in_co (ket_invariant (no_fresh_hit (B t))) (Pc t *\<^sub>V co_ext_final))\<^sup>2
                        + (dist_inv aao_in_co (ket_invariant {(x, y, D). D x = Some y}) (Pc t *\<^sub>V co_ext_final))\<^sup>2)\<close>
      apply (rule dist_inv_intersect)
      by auto
    also have \<open>\<dots> \<le> dist_inv aao_in_co (ket_invariant (no_fresh_hit (B t))) (Pc t *\<^sub>V co_ext_final)
                  + dist_inv aao_in_co (ket_invariant {(x, y, D). D x = Some y}) (Pc t *\<^sub>V co_ext_final)\<close>
      by (rule sqrt_sum_squares_le_sum) auto
    also have \<open>\<dots> \<le> (\<beta>t t + \<gamma> t) + b t\<close>
      using a_bound[of t] b_bound[of t] nfh by (simp add: oracle_in_co_def)
    finally show ?thesis
      by simp
  qed

  text \<open>Step 3: add the branches up. Orthogonal branches add in squares, so each later query costs its loss once in total.\<close>

  have L2_b: \<open>L2_set b UNIV \<le> 6 / sqrt N\<close>
  proof -
    have \<open>L2_set b UNIV = 6 / sqrt N * L2_set (\<lambda>t. norm (Pc t *\<^sub>V co_final)) UNIV\<close>
      unfolding b_def[abs_def] by (rule L2_set_right_distrib[symmetric]) simp
    also have \<open>L2_set (\<lambda>t. norm (Pc t *\<^sub>V co_final)) UNIV = norm co_final\<close>
      using sum_register_ket_norm[of Tco co_final] by (simp add: L2_set_def Pc_def)
    finally show ?thesis
      using norm_co_final by (simp add: divide_right_mono)
  qed

  have L2_one: \<open>L2_set (\<lambda>t. if cut_at t \<le> i then (if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) else 0) UNIV
      \<le> (if is_QueryStep (ext_program ! i) then 1 else 0)\<close> for i
  proof (cases \<open>is_QueryStep (ext_program ! i)\<close>)
    case True
    have \<open>L2_set (\<lambda>t. if cut_at t \<le> i then (if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) else 0) UNIV
        \<le> L2_set (\<lambda>t. norm (Pc t *\<^sub>V st i)) UNIV\<close>
      by (rule L2_set_mono) auto
    also have \<open>\<dots> = norm (st i)\<close>
      using sum_register_ket_norm[of Tco \<open>st i\<close>] by (simp add: L2_set_def Pc_def)
    also have \<open>\<dots> \<le> 1\<close>
      unfolding st_def
      using norm_exec_program_with \<open>valid_program (take i ext_program)\<close> norm_query' norm_initial_state_in_co
      by smt
    finally show ?thesis
      using True by simp
  next
    case False
    then show ?thesis
      by (simp add: L2_set_def)
  qed

  have L2_\<gamma>: \<open>L2_set \<gamma> UNIV \<le> g * (real (query_count program) + 1)\<close>
  proof -
    have \<open>L2_set \<gamma> UNIV = g * L2_set (\<lambda>t. \<Sum>i<length ext_program. if cut_at t \<le> i then (if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) else 0) UNIV\<close>
      unfolding \<gamma>_def[abs_def] by (rule L2_set_right_distrib[symmetric]) simp
    also have \<open>\<dots> \<le> g * (\<Sum>i<length ext_program. L2_set (\<lambda>t. if cut_at t \<le> i then (if is_QueryStep (ext_program ! i) then norm (Pc t *\<^sub>V st i) else 0) else 0) UNIV)\<close>
      by (intro mult_left_mono L2_set_sum_le) auto
    also have \<open>\<dots> \<le> g * (\<Sum>i<length ext_program. if is_QueryStep (ext_program ! i) then 1 else 0)\<close>
      by (intro mult_left_mono sum_mono L2_one) auto
    also have \<open>(\<Sum>i<length ext_program. if is_QueryStep (ext_program ! i) then 1 else 0 :: real) = real (query_count program) + 1\<close>
      by (simp only: query_count_as_sum) (simp add: ext_program_def)
    finally show ?thesis .
  qed

  have L2_D: \<open>L2_set D UNIV \<le> \<beta> + g * (real (query_count program) + 1) + 6 / sqrt N\<close>
  proof -
    have \<open>L2_set D UNIV \<le> L2_set (\<lambda>t. (\<beta>t t + \<gamma> t) + b t) UNIV\<close>
      apply (rule L2_set_mono)
      using D_bound apply simp
      by (simp add: D_def)
    also have \<open>\<dots> \<le> L2_set (\<lambda>t. \<beta>t t + \<gamma> t) UNIV + L2_set b UNIV\<close>
      by (rule L2_set_triangle_ineq)
    also have \<open>\<dots> \<le> (L2_set \<beta>t UNIV + L2_set \<gamma> UNIV) + L2_set b UNIV\<close>
      by (intro add_right_mono L2_set_triangle_ineq)
    also have \<open>\<dots> \<le> (\<beta> + g * (real (query_count program) + 1)) + 6 / sqrt N\<close>
      using L2_\<gamma> L2_b unfolding \<beta>_def \<beta>t_def[abs_def] by linarith
    finally show ?thesis
      by simp
  qed

  have \<open>(\<Sum>t\<in>UNIV. (D t)\<^sup>2) = (L2_set D UNIV)\<^sup>2\<close>
    by (simp add: L2_set_def sum_nonneg)
  also have \<open>\<dots> \<le> (\<beta> + g * (real (query_count program) + 1) + 6 / sqrt N)\<^sup>2\<close>
    using L2_D by (intro power_mono) auto
  finally have sumD0: \<open>(\<Sum>t\<in>UNIV. (D t)\<^sup>2) \<le> (\<beta> + g * (real (query_count program) + 1) + 6 / sqrt N)\<^sup>2\<close> .
  have eq: \<open>\<beta> + g * (real (query_count program) + 1) + 6 / sqrt N = \<beta> + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N\<close>
    by (simp add: g_def add_divide_distrib algebra_simps)
  have sumD: \<open>(\<Sum>t\<in>UNIV. (D t)\<^sup>2) \<le> (\<beta> + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close>
    using sumD0 unfolding eq .

  have sumP: \<open>(\<Sum>t\<in>UNIV. (\<Sum>h\<in>UNIV. \<Sum>x|h x \<in> B t x. measurement_probability adv_output (T (selfbutter (ket t)) *\<^sub>V final h) x) / CARD('x \<Rightarrow> 'y))
      \<le> (\<Sum>t\<in>UNIV. (D t)\<^sup>2)\<close>
    by (rule sum_mono) (rule branch_prob)
  show ?thesis
    using lhs sumP sumD unfolding final_def by linarith
qed

end (* context compressed_oracle *)

end
