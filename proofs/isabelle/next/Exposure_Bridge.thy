theory Exposure_Bridge
  imports Exposure
begin

text \<open>One protocol run, read two ways. Its steps may call the compressed oracle (the commitment slice) or the
  equality oracle (the secret check). Read A is the reading of the finalized target theorems: the compressed oracle is
  the queried oracle and the equality check is a fixed operation. Read B is the reading of the hybrid: the equality
  oracle is the queried oracle and the compressed query is a fixed operation on memory that holds the database. Both
  readings give the same state, so the bad norm at the cut that the target theorems use is bounded by the stopped
  exposure hybrid.\<close>

datatype ('mem,'x,'y,'z,'b) step2 =
    Plain \<open>'mem update\<close>
  | QP \<open>'x update \<Rightarrow> 'mem update\<close> \<open>'y update \<Rightarrow> 'mem update\<close>
  | QE \<open>'z update \<Rightarrow> 'mem update\<close> \<open>'b update \<Rightarrow> 'mem update\<close>

fun viewA :: \<open>('z \<Rightarrow> 'b::ab_group_add) \<Rightarrow> ('mem,'x,'y,'z,'b) step2 \<Rightarrow> ('mem,'x,'y::ab_group_add) program_step\<close> where
  \<open>viewA e (Plain U) = ProgramStep U\<close>
| \<open>viewA e (QP X Y) = QueryStep X Y\<close>
| \<open>viewA e (QE X Y) = ProgramStep ((X;Y) (function_oracle e))\<close>

fun contractive2 :: \<open>('mem,'x,'y,'z,'b) step2 \<Rightarrow> bool\<close> where
  \<open>contractive2 (Plain U) \<longleftrightarrow> norm U \<le> 1\<close>
| \<open>contractive2 (QP X Y) \<longleftrightarrow> compatible X Y\<close>
| \<open>contractive2 (QE X Y) \<longleftrightarrow> compatible X Y\<close>

fun keeps2 :: \<open>('t update \<Rightarrow> 'mem update) \<Rightarrow> 't \<Rightarrow> ('mem,'x,'y,'z,'b) step2 \<Rightarrow> bool\<close> where
  \<open>keeps2 T t (Plain U) \<longleftrightarrow> U o\<^sub>C\<^sub>L T (selfbutter (ket t)) = T (selfbutter (ket t)) o\<^sub>C\<^sub>L U\<close>
| \<open>keeps2 T t (QP X Y) \<longleftrightarrow> compatible X Y \<and> compatible X T \<and> compatible Y T\<close>
| \<open>keeps2 T t (QE X Y) \<longleftrightarrow> compatible X Y \<and> compatible X T \<and> compatible Y T\<close>

context compressed_oracle begin

fun viewB :: \<open>('mem,'x,'y,'z,'b) step2 \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b::ab_group_add) program_step\<close> where
  \<open>viewB (Plain U) = ProgramStep (Fst (Fst U))\<close>
| \<open>viewB (QP X Y) = ProgramStep ((Fst \<circ> (Fst \<circ> X); (Fst \<circ> (Fst \<circ> Y); Snd)) query')\<close>
| \<open>viewB (QE X Y) = QueryStep (Fst \<circ> (Fst \<circ> X)) (Fst \<circ> (Fst \<circ> Y))\<close>

lemma step_views:
  assumes \<open>contractive2 s\<close>
  shows \<open>exec_program_step_with query' (lift_program_step Fst (viewA e s)) \<psi> = exec_program_step e (viewB s) \<psi>\<close>
proof (cases s)
  case (Plain U)
  then show ?thesis
    by simp
next
  case (QP X Y)
  then show ?thesis
    by simp
next
  case (QE X Y)
  with assms have c: \<open>compatible X Y\<close>
    by simp
  have r: \<open>register (Fst \<circ> Fst :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
    by simp
  have \<open>((Fst \<circ> Fst) \<circ> X; (Fst \<circ> Fst) \<circ> Y) = (Fst \<circ> Fst) \<circ> (X;Y)\<close>
    using Laws_Quantum.register_comp_pair[of \<open>Fst \<circ> Fst\<close> X Y] r c by simp
  then have eq: \<open>(Fst \<circ> (Fst \<circ> X); Fst \<circ> (Fst \<circ> Y)) = Fst \<circ> (Fst \<circ> (X;Y))\<close>
    by (simp only: comp_assoc)
  have app: \<open>(Fst \<circ> (Fst \<circ> X); Fst \<circ> (Fst \<circ> Y)) (function_oracle e) = Fst (Fst ((X;Y) (function_oracle e)))\<close>
    using fun_cong[OF eq, of \<open>function_oracle e\<close>] by simp
  show ?thesis
    by (simp only: QE viewA.simps viewB.simps lift_program_step.simps exec_program_step_with.simps
        exec_program_step.simps app comp_apply)
qed

lemma two_views:
  assumes \<open>list_all contractive2 p\<close>
  shows \<open>exec_program_with query' (lift_program Fst (map (viewA e) p)) \<psi> = exec_program e (map viewB p) \<psi>\<close>
  using assms
proof (induction p arbitrary: \<psi>)
  case Nil
  then show ?case
    by (simp add: exec_program_with_def lift_program_def)
next
  case (Cons s p)
  have \<open>exec_program_with query' (lift_program Fst (map (viewA e) (s # p))) \<psi>
      = exec_program_with query' (lift_program Fst (map (viewA e) p)) (exec_program_step_with query' (lift_program_step Fst (viewA e s)) \<psi>)\<close>
    by (simp add: exec_program_with_def lift_program_def)
  also have \<open>\<dots> = exec_program e (map viewB p) (exec_program_step_with query' (lift_program_step Fst (viewA e s)) \<psi>)\<close>
    by (rule Cons.IH) (use Cons.prems in simp)
  also have \<open>\<dots> = exec_program e (map viewB (s # p)) \<psi>\<close>
    using Cons.prems by (simp add: step_views)
  finally show ?case .
qed

lemma contractive_viewB:
  assumes \<open>contractive2 s\<close>
  shows \<open>contractive_step (viewB s :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b::ab_group_add) program_step)\<close>
proof (cases s)
  case (Plain U)
  with assms show ?thesis
    by (simp add: register_norm)
next
  case (QP X Y)
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  from assms QP have [register]: \<open>compatible X Y\<close>
    by simp
  have c1: \<open>compatible (Fst \<circ> (Fst \<circ> X)) (Fst \<circ> (Fst \<circ> Y) :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
    by simp
  have c2: \<open>compatible (Fst \<circ> (Fst \<circ> X)) (Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
    by simp
  have c3: \<open>compatible (Fst \<circ> (Fst \<circ> Y)) (Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
    by simp
  have \<open>compatible (Fst \<circ> (Fst \<circ> X)) (Fst \<circ> (Fst \<circ> Y); Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
    using c1 c3 c2 by (rule Laws_Quantum.compatible3')
  then have \<open>register (Fst \<circ> (Fst \<circ> X); (Fst \<circ> (Fst \<circ> Y); Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update))\<close>
    by simp
  then have \<open>norm ((Fst \<circ> (Fst \<circ> X); (Fst \<circ> (Fst \<circ> Y); Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)) query') = 1\<close>
    by (simp add: register_norm)
  then show ?thesis
    using QP by simp
next
  case (QE X Y)
  with assms have [register]: \<open>compatible X Y\<close>
    by simp
  show ?thesis
    using QE by simp
qed

lemma keeps_viewA:
  assumes \<open>keeps2 T t s\<close>
  shows \<open>step_keeps T t (viewA e s)\<close>
proof (cases s)
  case (QE X Y)
  with assms have \<open>compatible (X;Y) T\<close>
    by simp
  then show ?thesis
    using QE swap_registers by simp
qed (use assms in simp_all)

lemma keeps_viewB:
  fixes T :: \<open>'t update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>register T\<close>
  assumes \<open>keeps2 T t s\<close>
  shows \<open>step_keeps (Fst \<circ> (Fst \<circ> T)) t (viewB s :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b::ab_group_add) program_step)\<close>
proof (cases s)
  case (Plain U)
  with assms show ?thesis
    by (simp add: register_mult)
next
  case (QP X Y)
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  from assms QP have [register]: \<open>compatible X Y\<close> \<open>compatible X T\<close> \<open>compatible Y T\<close>
    by simp_all
  have cQ: \<open>compatible (Fst \<circ> (Fst \<circ> X); (Fst \<circ> (Fst \<circ> Y); Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)) (Fst \<circ> (Fst \<circ> T))\<close>
    by simp
  show ?thesis
    using QP swap_registers[OF cQ, of query' \<open>selfbutter (ket t)\<close>] by simp
next
  case (QE X Y)
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  from assms QE have [register]: \<open>compatible X Y\<close> \<open>compatible X T\<close> \<open>compatible Y T\<close>
    by simp_all
  show ?thesis
    using QE by simp
qed

theorem exposure_cut:
  fixes p :: \<open>('mem,'x,'y,'z::finite,'b::ab_group_add) step2 list\<close>
    and E :: \<open>'z \<Rightarrow> 'z \<Rightarrow> 'b\<close>
    and T :: \<open>'t::finite update \<Rightarrow> 'mem update\<close>
    and cut_at :: \<open>'t \<Rightarrow> nat\<close>
    and G :: \<open>'t \<Rightarrow> ('x \<rightharpoonup> 'y) set\<close>
  assumes [register]: \<open>register T\<close>
  assumes cp: \<open>list_all contractive2 p\<close>
  assumes n1: \<open>norm \<psi> \<le> 1\<close>
  assumes planted: \<open>\<And>s x. x \<noteq> s \<Longrightarrow> E s x = 0\<close>
  assumes cle: \<open>\<And>t. cut_at t \<le> length p\<close>
  assumes keeps: \<open>\<And>t j. cut_at t \<le> j \<Longrightarrow> j < length p \<Longrightarrow> keeps2 T t (p!j)\<close>
  defines \<open>cutA \<equiv> \<lambda>e t. Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V
      exec_program_with query' (lift_program Fst (take (cut_at t) (map (viewA e) p))) ((\<psi> \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty)\<close>
  assumes kill: \<open>\<And>t. dist_inv Snd (ket_invariant (G t)) (cutA (\<lambda>_. 0) t) = 0\<close>
  shows \<open>(\<Sum>s\<in>UNIV. \<Sum>t\<in>UNIV. (dist_inv Snd (ket_invariant (G t)) (cutA (E s) t))\<^sup>2)
       \<le> 4 * (real (query_count (map viewB p)))\<^sup>2\<close>
proof -
  define \<psi>0 where \<open>\<psi>0 = (\<psi> \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket (Map.empty :: 'x \<rightharpoonup> 'y)\<close>
  define pB where \<open>pB = map viewB p\<close>
  define T' :: \<open>'t update \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update\<close> where \<open>T' = Fst \<circ> (Fst \<circ> T)\<close>
  define Pi where \<open>Pi t = (Snd (Proj (- ket_invariant (G t))) :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close> for t
  have rT': \<open>register T'\<close>
    by (simp add: T'_def)
  have eqv: \<open>cutA e t = T' (selfbutter (ket t)) *\<^sub>V exec_program e (take (cut_at t) pB) \<psi>0\<close> for e t
  proof -
    have \<open>list_all contractive2 (take (cut_at t) p)\<close>
      using cp by (auto simp: list_all_iff dest: in_set_takeD)
    then show ?thesis
      unfolding cutA_def T'_def pB_def \<psi>0_def by (simp add: take_map two_views)
  qed
  have di: \<open>dist_inv Snd (ket_invariant (G t)) v = norm (Pi t *\<^sub>V v)\<close> for t v
    by (simp add: dist_inv_def Pi_def)
  have cpB: \<open>contractive_program pB\<close>
    using cp by (simp add: pB_def contractive_program_def list_all_iff contractive_viewB)
  have n0: \<open>norm \<psi>0 \<le> 1\<close>
    using n1 by (simp add: \<psi>0_def norm_tensor_ell2)
  have nPi: \<open>norm (Pi t) \<le> 1\<close> for t
    by (simp add: Pi_def register_norm norm_Proj_leq1)
  have cleB: \<open>cut_at t \<le> length pB\<close> for t
    using cle by (simp add: pB_def)
  have keepsB: \<open>step_keeps T' t (pB!j)\<close> if \<open>cut_at t \<le> j\<close> \<open>j < length pB\<close> for t j
    using keeps_viewB[OF _ keeps[OF that(1)]] that by (simp add: pB_def T'_def)
  have killB: \<open>Pi t *\<^sub>V (T' (selfbutter (ket t)) *\<^sub>V exec_program (\<lambda>_. 0) (take (cut_at t) pB) \<psi>0) = 0\<close> for t
    using kill[of t] by (simp add: eqv di)
  have main: \<open>(\<Sum>s\<in>UNIV. \<Sum>t\<in>UNIV. (norm (Pi t *\<^sub>V (T' (selfbutter (ket t)) *\<^sub>V exec_program (E s) (take (cut_at t) pB) \<psi>0)))\<^sup>2)
      \<le> 4 * (real (query_count pB))\<^sup>2\<close>
    by (rule exposure_stopped[OF rT' cpB n0 nPi planted cleB keepsB killB])
  show ?thesis
    using main by (simp add: eqv di pB_def)
qed

end (* context compressed_oracle *)

end
