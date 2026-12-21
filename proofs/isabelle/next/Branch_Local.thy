theory Branch_Local
  imports Exposure_Bridge
begin

text \<open>Two programs that act the same on every branch whose cut has not yet come agree, on each branch,
  up to that branch's cut. This is what lets a run reveal an attempt's secret after the attempt has closed:
  the reveal step differs between secrets only on branches already cut, and those branches are kept.\<close>

lemma branch_sum:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'm update\<close>
  assumes [register]: \<open>register T\<close>
  shows \<open>(\<Sum>t\<in>UNIV. T (selfbutter (ket t)) *\<^sub>V v) = v\<close>
proof -
  have \<open>(\<Sum>t\<in>UNIV. T (selfbutter (ket t))) = T (\<Sum>t\<in>UNIV. selfbutter (ket t))\<close>
    by (rule complex_vector.linear_sum[OF clinear_register, symmetric]) simp
  also have \<open>\<dots> = id_cblinfun\<close>
    by (simp add: register_of_id)
  finally have s: \<open>(\<Sum>t\<in>UNIV. T (selfbutter (ket t))) = id_cblinfun\<close> .
  have \<open>(\<Sum>t\<in>UNIV. T (selfbutter (ket t)) *\<^sub>V v) = (\<Sum>t\<in>UNIV. T (selfbutter (ket t))) *\<^sub>V v\<close>
    by (simp add: cblinfun.sum_left)
  then show ?thesis
    using s by simp
qed

theorem branch_local:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'm update\<close>
    and c :: \<open>'t \<Rightarrow> nat\<close>
    and h :: \<open>'x \<Rightarrow> 'y::ab_group_add\<close>
    and pa pb :: \<open>('m,'x,'y) program\<close>
  assumes [register]: \<open>register T\<close>
  assumes len: \<open>length pa = length pb\<close>
  assumes keeps_a: \<open>\<And>t j. c t \<le> j \<Longrightarrow> j < length pa \<Longrightarrow> step_keeps T t (pa!j)\<close>
  assumes keeps_b: \<open>\<And>t j. c t \<le> j \<Longrightarrow> j < length pb \<Longrightarrow> step_keeps T t (pb!j)\<close>
  assumes agree: \<open>\<And>t j. j < c t \<Longrightarrow> j < length pa \<Longrightarrow>
      step_op h (pa!j) o\<^sub>C\<^sub>L T (selfbutter (ket t)) = step_op h (pb!j) o\<^sub>C\<^sub>L T (selfbutter (ket t))\<close>
  shows \<open>T (selfbutter (ket t)) *\<^sub>V exec_program h (take (c t) pa) \<psi> = T (selfbutter (ket t)) *\<^sub>V exec_program h (take (c t) pb) \<psi>\<close>
proof -
  define P where \<open>P t = T (selfbutter (ket t))\<close> for t
  define ea eb where \<open>ea j = exec_program h (take j pa) \<psi>\<close> and \<open>eb j = exec_program h (take j pb) \<psi>\<close> for j
  have inv: \<open>\<forall>t. j \<le> c t \<longrightarrow> P t *\<^sub>V ea j = P t *\<^sub>V eb j\<close> if \<open>j \<le> length pa\<close> for j
    using that
  proof (induction j)
    case 0
    then show ?case
      by (simp add: ea_def eb_def)
  next
    case (Suc j)
    then have j: \<open>j < length pa\<close> \<open>j < length pb\<close>
      using len by simp_all
    have IH: \<open>P t *\<^sub>V ea j = P t *\<^sub>V eb j\<close> if \<open>j \<le> c t\<close> for t
      using Suc that by simp
    define A B where \<open>A = step_op h (pa!j)\<close> and \<open>B = step_op h (pb!j)\<close>
    have ea: \<open>ea (Suc j) = A *\<^sub>V ea j\<close> and eb: \<open>eb (Suc j) = B *\<^sub>V eb j\<close>
      using j by (simp_all add: ea_def eb_def A_def B_def take_Suc_conv_app_nth exec_program_append exec_step_op)
    show ?case
    proof (intro allI impI)
      fix t
      assume ct: \<open>Suc j \<le> c t\<close>
      have tm: \<open>P t *\<^sub>V (A *\<^sub>V (P t' *\<^sub>V ea j)) = P t *\<^sub>V (B *\<^sub>V (P t' *\<^sub>V eb j))\<close> for t'
      proof (cases \<open>c t' \<le> j\<close>)
        case True
        then have tt: \<open>t' \<noteq> t\<close>
          using ct by auto
        have kA: \<open>A o\<^sub>C\<^sub>L P t' = P t' o\<^sub>C\<^sub>L A\<close>
          unfolding A_def P_def by (rule step_op_keeps) (rule keeps_a[OF True j(1)])
        have kB: \<open>B o\<^sub>C\<^sub>L P t' = P t' o\<^sub>C\<^sub>L B\<close>
          unfolding B_def P_def by (rule step_op_keeps) (rule keeps_b[OF True j(2)])
        have o: \<open>P t o\<^sub>C\<^sub>L P t' = 0\<close>
          using tt by (simp add: P_def branch_orth)
        have zA: \<open>P t *\<^sub>V (A *\<^sub>V (P t' *\<^sub>V v)) = 0\<close> for v
        proof -
          have \<open>P t *\<^sub>V (A *\<^sub>V (P t' *\<^sub>V v)) = (P t o\<^sub>C\<^sub>L (A o\<^sub>C\<^sub>L P t')) *\<^sub>V v\<close>
            by simp
          also have \<open>\<dots> = ((P t o\<^sub>C\<^sub>L P t') o\<^sub>C\<^sub>L A) *\<^sub>V v\<close>
            by (simp add: kA cblinfun_compose_assoc)
          finally show ?thesis
            by (simp add: o)
        qed
        have zB: \<open>P t *\<^sub>V (B *\<^sub>V (P t' *\<^sub>V v)) = 0\<close> for v
        proof -
          have \<open>P t *\<^sub>V (B *\<^sub>V (P t' *\<^sub>V v)) = (P t o\<^sub>C\<^sub>L (B o\<^sub>C\<^sub>L P t')) *\<^sub>V v\<close>
            by simp
          also have \<open>\<dots> = ((P t o\<^sub>C\<^sub>L P t') o\<^sub>C\<^sub>L B) *\<^sub>V v\<close>
            by (simp add: kB cblinfun_compose_assoc)
          finally show ?thesis
            by (simp add: o)
        qed
        show ?thesis
          by (simp add: zA zB)
      next
        case False
        then have jc: \<open>j < c t'\<close>
          by simp
        have ag: \<open>A o\<^sub>C\<^sub>L P t' = B o\<^sub>C\<^sub>L P t'\<close>
          unfolding A_def B_def P_def by (rule agree[OF jc j(1)])
        have \<open>A *\<^sub>V (P t' *\<^sub>V ea j) = B *\<^sub>V (P t' *\<^sub>V ea j)\<close>
          by (metis ag cblinfun_apply_cblinfun_compose)
        also have \<open>\<dots> = B *\<^sub>V (P t' *\<^sub>V eb j)\<close>
          using IH[of t'] jc by simp
        finally show ?thesis
          by simp
      qed
      have \<open>P t *\<^sub>V ea (Suc j) = P t *\<^sub>V (A *\<^sub>V (\<Sum>t'\<in>UNIV. P t' *\<^sub>V ea j))\<close>
        unfolding ea P_def using branch_sum[of T \<open>ea j\<close>] by simp
      also have \<open>\<dots> = (\<Sum>t'\<in>UNIV. P t *\<^sub>V (A *\<^sub>V (P t' *\<^sub>V ea j)))\<close>
        by (simp add: cblinfun.sum_right)
      also have \<open>\<dots> = (\<Sum>t'\<in>UNIV. P t *\<^sub>V (B *\<^sub>V (P t' *\<^sub>V eb j)))\<close>
        by (rule sum.cong) (simp_all add: tm)
      also have \<open>\<dots> = P t *\<^sub>V (B *\<^sub>V (\<Sum>t'\<in>UNIV. P t' *\<^sub>V eb j))\<close>
        by (simp add: cblinfun.sum_right)
      also have \<open>\<dots> = P t *\<^sub>V eb (Suc j)\<close>
        unfolding eb P_def using branch_sum[of T \<open>eb j\<close>] by simp
      finally show \<open>P t *\<^sub>V ea (Suc j) = P t *\<^sub>V eb (Suc j)\<close> .
    qed
  qed
  show ?thesis
  proof (cases \<open>c t \<le> length pa\<close>)
    case True
    then show ?thesis
      using inv[OF True] by (simp add: P_def ea_def eb_def)
  next
    case False
    then have \<open>take (c t) pa = pa\<close> \<open>take (c t) pb = pb\<close>
      using len by simp_all
    moreover have \<open>length pa \<le> c t\<close>
      using False by simp
    have i: \<open>P t *\<^sub>V ea (length pa) = P t *\<^sub>V eb (length pa)\<close>
      using inv[of \<open>length pa\<close>] \<open>length pa \<le> c t\<close> by simp
    have \<open>ea (length pa) = exec_program h (take (c t) pa) \<psi>\<close> \<open>eb (length pa) = exec_program h (take (c t) pb) \<psi>\<close>
      using \<open>take (c t) pa = pa\<close> \<open>take (c t) pb = pb\<close> len by (simp_all add: ea_def eb_def)
    then show ?thesis
      using i by (simp add: P_def)
  qed
qed

section \<open>The cut runs of the bridge\<close>

fun agree2 :: \<open>('t update \<Rightarrow> 'mem update) \<Rightarrow> 't \<Rightarrow> ('mem,'x,'y,'z,'b) step2 \<Rightarrow> ('mem,'x,'y,'z,'b) step2 \<Rightarrow> bool\<close> where
  \<open>agree2 T t (Plain Ua) (Plain Ub) \<longleftrightarrow> Ua o\<^sub>C\<^sub>L T (selfbutter (ket t)) = Ub o\<^sub>C\<^sub>L T (selfbutter (ket t))\<close>
| \<open>agree2 T t a b \<longleftrightarrow> a = b\<close>

context compressed_oracle begin

lemma agree2_viewB:
  fixes T :: \<open>'t update \<Rightarrow> 'mem update\<close>
  assumes [register]: \<open>register T\<close>
  assumes \<open>agree2 T t a b\<close>
  shows \<open>step_op e (viewB a :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b::ab_group_add) program_step) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) (selfbutter (ket t))
       = step_op e (viewB b) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) (selfbutter (ket t))\<close>
proof (cases a)
  case (Plain Ua)
  show ?thesis
  proof (cases b)
    case (Plain Ub)
    with \<open>a = Plain Ua\<close> assms(2) have eq: \<open>Ua o\<^sub>C\<^sub>L T (selfbutter (ket t)) = Ub o\<^sub>C\<^sub>L T (selfbutter (ket t))\<close>
      by simp
    have \<open>step_op e (viewB a :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b) program_step) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) (selfbutter (ket t))
        = Fst (Fst Ua) o\<^sub>C\<^sub>L Fst (Fst (T (selfbutter (ket t))))\<close>
      using \<open>a = Plain Ua\<close> by (simp add: step_op_def)
    also have \<open>\<dots> = Fst (Fst (Ua o\<^sub>C\<^sub>L T (selfbutter (ket t))))\<close>
      by (simp only: register_mult[of Fst] register_mult[of \<open>Fst :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update\<close>] register_Fst)
    also have \<open>\<dots> = Fst (Fst (Ub o\<^sub>C\<^sub>L T (selfbutter (ket t))))\<close>
      by (simp only: eq)
    also have \<open>\<dots> = Fst (Fst Ub) o\<^sub>C\<^sub>L Fst (Fst (T (selfbutter (ket t))))\<close>
      by (simp only: register_mult[of Fst] register_mult[of \<open>Fst :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update\<close>] register_Fst)
    also have \<open>\<dots> = step_op e (viewB b :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b) program_step) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) (selfbutter (ket t))\<close>
      using Plain by (simp add: step_op_def)
    finally show ?thesis .
  qed (use assms(2) \<open>a = Plain Ua\<close> in simp_all)
qed (use assms(2) in simp_all)

theorem cut_local:
  fixes T :: \<open>'t::finite update \<Rightarrow> 'mem update\<close>
    and pa pb :: \<open>('mem,'x,'y,'z::finite,'b::ab_group_add) step2 list\<close>
    and \<psi> :: \<open>(('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) ell2\<close>
  assumes [register]: \<open>register T\<close>
  assumes cpa: \<open>list_all contractive2 pa\<close> and cpb: \<open>list_all contractive2 pb\<close>
  assumes len: \<open>length pa = length pb\<close>
  assumes ka: \<open>\<And>t j. c t \<le> j \<Longrightarrow> j < length pa \<Longrightarrow> keeps2 T t (pa!j)\<close>
  assumes kb: \<open>\<And>t j. c t \<le> j \<Longrightarrow> j < length pb \<Longrightarrow> keeps2 T t (pb!j)\<close>
  assumes ag: \<open>\<And>t j. j < c t \<Longrightarrow> j < length pa \<Longrightarrow> agree2 T t (pa!j) (pb!j)\<close>
  shows \<open>Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V exec_program_with query' (lift_program Fst (take (c t) (map (viewA e) pa))) \<psi>
       = Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V exec_program_with query' (lift_program Fst (take (c t) (map (viewA e) pb))) \<psi>\<close>
proof -
  define T' :: \<open>'t update \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update\<close> where \<open>T' = Fst \<circ> (Fst \<circ> T)\<close>
  have rT': \<open>register T'\<close>
    by (simp add: T'_def)
  have ex: \<open>exec_program_with query' (lift_program Fst (take (c t) (map (viewA e) p))) \<psi> = exec_program e (take (c t) (map viewB p)) \<psi>\<close>
    if \<open>list_all contractive2 p\<close> for p :: \<open>('mem,'x,'y,'z,'b) step2 list\<close>
  proof -
    have \<open>list_all contractive2 (take (c t) p)\<close>
      using that by (auto simp: list_all_iff dest: in_set_takeD)
    then show ?thesis
      by (simp add: take_map two_views)
  qed
  have \<open>T' (selfbutter (ket t)) *\<^sub>V exec_program e (take (c t) (map viewB pa)) \<psi>
      = T' (selfbutter (ket t)) *\<^sub>V exec_program e (take (c t) (map viewB pb)) \<psi>\<close>
  proof (rule branch_local[OF rT'])
    show \<open>length (map viewB pa) = length (map viewB pb)\<close>
      using len by simp
    show \<open>step_keeps T' t' (map viewB pa ! j)\<close> if \<open>c t' \<le> j\<close> \<open>j < length (map viewB pa)\<close> for t' j
      using that ka[of t' j] unfolding T'_def by (simp add: keeps_viewB)
    show \<open>step_keeps T' t' (map viewB pb ! j)\<close> if \<open>c t' \<le> j\<close> \<open>j < length (map viewB pb)\<close> for t' j
      using that kb[of t' j] unfolding T'_def by (simp add: keeps_viewB)
    show \<open>step_op e (map viewB pa ! j) o\<^sub>C\<^sub>L T' (selfbutter (ket t')) = step_op e (map viewB pb ! j) o\<^sub>C\<^sub>L T' (selfbutter (ket t'))\<close>
      if \<open>j < c t'\<close> \<open>j < length (map viewB pa)\<close> for t' j
    proof -
      have \<open>agree2 T t' (pa!j) (pb!j)\<close>
        using that ag[of j t'] by simp
      then have \<open>step_op e (viewB (pa!j) :: (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y), 'z, 'b) program_step) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) (selfbutter (ket t'))
          = step_op e (viewB (pb!j)) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) (selfbutter (ket t'))\<close>
        by (rule agree2_viewB[OF assms(1)])
      then show ?thesis
        using that len unfolding T'_def by simp
    qed
  qed
  then show ?thesis
    using ex[OF cpa] ex[OF cpb] by (simp add: T'_def)
qed

end (* context compressed_oracle *)

end
