theory Game
  imports Safety Compressed_Oracles.CO_Invariants
begin

text \<open>The concrete game, step G2: a compressed-oracle query whose input lies outside a set \<open>Fr\<close> never adds a
  database entry in \<open>Fr\<close>. In the routed game the inputs that carry an attempt's true secret form \<open>Fr\<close>; with the
  zero equality oracle no query is ever routed there, so no fresh hit can appear (the \<open>kill\<close> hypothesis).\<close>

context compressed_oracle begin

lemma preserves_avoid_generic:
  fixes query query1 and Fr :: \<open>'x set\<close>
  assumes query_local: \<open>query = controlled_op (\<lambda>x. (Fst; Snd o function_at x) query1)\<close>
  shows \<open>preserves_ket query {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}
                             {(x, y, D). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)} 0\<close>
proof -
  define K where \<open>K z = ket_invariant {(z::'x, y::'y, D::'x\<rightharpoonup>'y) | y D. \<forall>x'\<in>Fr. D x' = None}\<close> for z
  have K1: \<open>ket_invariant {(a::'x, y::'y, D::'x\<rightharpoonup>'y). a = z} = lift_invariant reg_1_3 (ket_invariant {z})\<close> for z
    unfolding reg_1_3_def
    apply (subst lift_Fst_ket_inv)
    by (rule arg_cong[where f=ket_invariant]) auto
  have Kx: \<open>ket_invariant {(a::'x, y::'y, D::'x\<rightharpoonup>'y). D x' = None} = lift_invariant (reg_3_3 o function_at x') (ket_invariant {None})\<close> for x'
    unfolding reg_3_3_def
    apply (simp add: lift_invariant_comp)
    apply (subst lift_invariant_function_at_ket_inv)
    apply (subst lift_Snd_ket_inv)
    apply (subst lift_Snd_ket_inv)
    by (rule arg_cong[where f=ket_invariant]) auto
  have Kform: \<open>K z = lift_invariant reg_1_3 (ket_invariant {z}) \<sqinter> (INF x'\<in>Fr. lift_invariant (reg_3_3 o function_at x') (ket_invariant {None}))\<close> for z
  proof -
    have \<open>K z = ket_invariant ({(a::'x, y::'y, D::'x\<rightharpoonup>'y). a = z} \<inter> (INF x'\<in>Fr. {(a, y, D). D x' = None}))\<close>
      unfolding K_def by (rule arg_cong[where f=ket_invariant]) auto
    also have \<open>\<dots> = ket_invariant {(a::'x, y::'y, D::'x\<rightharpoonup>'y). a = z} \<sqinter> (INF x'\<in>Fr. ket_invariant {(a::'x, y::'y, D::'x\<rightharpoonup>'y). D x' = None})\<close>
      by (simp add: ket_invariant_inter[symmetric] ket_invariant_INF)
    also have \<open>\<dots> = lift_invariant reg_1_3 (ket_invariant {z}) \<sqinter> (INF x'\<in>Fr. lift_invariant (reg_3_3 o function_at x') (ket_invariant {None}))\<close>
      by (simp only: K1 Kx)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule inv_split_reg_query_generic[where X=\<open>reg_1_3\<close> and Y=\<open>reg_2_3\<close> and H=\<open>reg_3_3\<close> and K=K
        and x=\<open>\<lambda>x. x\<close> and M=\<open>-Fr\<close> and ?I1.0=\<open>\<lambda>_. \<top>\<close> and ?J1.0=\<open>\<lambda>_. \<top>\<close>, OF query_local])
    show \<open>query = (reg_1_3;(reg_2_3;reg_3_3)) query\<close>
      by (auto simp add: pair_Fst_Snd reg_1_3_def reg_2_3_def reg_3_3_def)
    show \<open>compatible reg_1_3 reg_2_3\<close> \<open>compatible reg_1_3 reg_3_3\<close> \<open>compatible reg_2_3 reg_3_3\<close>
      by simp_all
    show \<open>compatible_register_invariant reg_2_3 (K z)\<close> if \<open>z \<in> -Fr\<close> for z
      unfolding Kform
      apply (rule compatible_register_invariant_inter, simp)
       apply (rule compatible_register_invariant_compatible_register)
       apply simp
      apply (rule compatible_register_invariant_INF, simp)
      apply (rule compatible_register_invariant_compatible_register)
      by simp
    show \<open>compatible_register_invariant (reg_3_3 o function_at z) (K z)\<close> if \<open>z \<in> -Fr\<close> for z
      unfolding Kform
      apply (rule compatible_register_invariant_inter, simp)
       apply (rule compatible_register_invariant_compatible_register)
       apply simp
      apply (rule compatible_register_invariant_INF, simp)
      apply (rule compatible_register_invariant_compatible_register)
      subgoal for x'
      proof -
        assume \<open>x' \<in> Fr\<close>
        then have \<open>z \<noteq> x'\<close>
          using that by auto
        then have \<open>compatible (function_at z :: 'y option update \<Rightarrow> ('x \<rightharpoonup> 'y) update) (function_at x')\<close>
          by (rule compatible_function_at)
        then show ?thesis
          by (rule compatible_comp_inner) simp
      qed
      done
    show \<open>ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}
      \<le> (SUP z\<in>-Fr. K z \<sqinter> lift_invariant (reg_2_3;reg_3_3 \<circ> function_at z) \<top>)\<close>
      by (auto simp: K_def ket_invariant_SUP[symmetric])
    show \<open>K z \<sqinter> lift_invariant (reg_2_3;reg_3_3 \<circ> function_at z) \<top>
      \<le> ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}\<close> if \<open>z \<in> -Fr\<close> for z
      using that by (auto simp: K_def)
    show \<open>preserves query1 \<top> \<top> 0\<close>
      by simp
    show \<open>orthogonal_spaces (K z) (K z')\<close> if \<open>z \<in> -Fr\<close> \<open>z' \<in> -Fr\<close> \<open>z \<noteq> z'\<close> for z z'
      unfolding K_def orthogonal_spaces_ket using that by auto
    show \<open>K z \<le> lift_invariant reg_1_3 (ket_invariant {z})\<close> if \<open>z \<in> -Fr\<close> for z
      unfolding Kform by (rule inf.cobounded1)
    show \<open>0 \<le> (0::real)\<close>
      by simp
    show \<open>finite (-Fr)\<close>
      by simp
  qed
qed

lemmas preserves_avoid' = preserves_avoid_generic[OF query'_local]

text \<open>Step G3a. A run whose every step maps one subspace into the next ends in the last subspace, and a final
  state inside ``no fresh hit'' has distance 0 from it on every branch of the record.\<close>

lemma exec_with_chain:
  fixes p :: \<open>('m,'x,'y) program\<close> and I :: \<open>nat \<Rightarrow> ('m \<times> 'o) ell2 ccsubspace\<close>
  assumes step: \<open>\<And>j v. j < length p \<Longrightarrow> v \<in> space_as_set (I j) \<Longrightarrow> exec_program_step_with Q (p!j) v \<in> space_as_set (I (Suc j))\<close>
  assumes init: \<open>\<psi> \<in> space_as_set (I 0)\<close>
  shows \<open>exec_program_with Q (take n p) \<psi> \<in> space_as_set (I (min n (length p)))\<close>
proof (induction n)
  case 0
  then show ?case
    using init by simp
next
  case (Suc n)
  show ?case
  proof (cases \<open>n < length p\<close>)
    case True
    have \<open>exec_program_with Q (take (Suc n) p) \<psi> = exec_program_step_with Q (p!n) (exec_program_with Q (take n p) \<psi>)\<close>
      using True by (simp add: take_Suc_conv_app_nth exec_program_with_append)
    moreover have \<open>exec_program_with Q (take n p) \<psi> \<in> space_as_set (I n)\<close>
      using Suc True by simp
    ultimately show ?thesis
      using step[OF True] True by simp
  next
    case False
    then show ?thesis
      using Suc by simp
  qed
qed

lemma kill_from_inv:
  fixes T :: \<open>'t update \<Rightarrow> 'mem update\<close> and G :: \<open>('x \<rightharpoonup> 'y) set\<close>
    and v :: \<open>(('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) ell2\<close>
  assumes [register]: \<open>register T\<close>
  assumes inv: \<open>v \<in> space_as_set (lift_invariant Snd (ket_invariant G))\<close>
  shows \<open>dist_inv Snd (ket_invariant G) (Fst (Fst (T a)) *\<^sub>V v) = 0\<close>
proof -
  have fx: \<open>Snd (Proj (ket_invariant G)) *\<^sub>V v = v\<close>
    using inv by (metis Proj_lift_invariant Proj_fixes_image register_Snd)
  have z: \<open>Snd (Proj (- ket_invariant G)) *\<^sub>V v = 0\<close>
  proof -
    have \<open>Snd (Proj (- ket_invariant G)) = Snd (id_cblinfun - Proj (ket_invariant G))\<close>
      by (simp add: Proj_ortho_compl)
    also have \<open>\<dots> = id_cblinfun - Snd (Proj (ket_invariant G))\<close>
      by (simp add: register_minus register_of_id)
    finally have e: \<open>Snd (Proj (- ket_invariant G)) = id_cblinfun - Snd (Proj (ket_invariant G))\<close> .
    have \<open>Snd (Proj (- ket_invariant G)) *\<^sub>V v = v - Snd (Proj (ket_invariant G)) *\<^sub>V v\<close>
      unfolding e by (simp only: cblinfun.diff_left id_cblinfun.rep_eq)
    then show ?thesis
      using fx by simp
  qed
  have c: \<open>compatible Snd (Fst \<circ> (Fst \<circ> T))\<close>
    by simp
  have \<open>Snd (Proj (- ket_invariant G)) *\<^sub>V (Fst (Fst (T a)) *\<^sub>V v) = Fst (Fst (T a)) *\<^sub>V (Snd (Proj (- ket_invariant G)) *\<^sub>V v)\<close>
  proof -
    have sw: \<open>Snd (Proj (- ket_invariant G)) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) a = (Fst \<circ> (Fst \<circ> T)) a o\<^sub>C\<^sub>L Snd (Proj (- ket_invariant G))\<close>
      by (rule swap_registers[OF c])
    have \<open>Snd (Proj (- ket_invariant G)) *\<^sub>V (Fst (Fst (T a)) *\<^sub>V v) = (Snd (Proj (- ket_invariant G)) o\<^sub>C\<^sub>L (Fst \<circ> (Fst \<circ> T)) a) *\<^sub>V v\<close>
      by simp
    also have \<open>\<dots> = ((Fst \<circ> (Fst \<circ> T)) a o\<^sub>C\<^sub>L Snd (Proj (- ket_invariant G))) *\<^sub>V v\<close>
      by (simp only: sw)
    also have \<open>\<dots> = Fst (Fst (T a)) *\<^sub>V (Snd (Proj (- ket_invariant G)) *\<^sub>V v)\<close>
      by simp
    finally show ?thesis .
  qed
  then show ?thesis
    by (simp add: dist_inv_def z)
qed


text \<open>Step G3b. The zero equality oracle does nothing, and a marked query whose input lies outside \<open>Fr\<close> keeps
  the database empty on \<open>Fr\<close> and keeps every side invariant the query does not touch.\<close>

lemma preserves0_apply:
  assumes \<open>preserves U I J 0\<close> \<open>\<psi> \<in> space_as_set I\<close>
  shows \<open>U *\<^sub>V \<psi> \<in> space_as_set J\<close>
proof -
  have \<open>norm (U *\<^sub>V \<psi> - Proj J *\<^sub>V U *\<^sub>V \<psi>) \<le> 0\<close>
    using assms by (simp add: preserves_def)
  then have \<open>U *\<^sub>V \<psi> = Proj J *\<^sub>V U *\<^sub>V \<psi>\<close>
    by simp
  then show ?thesis
    by (metis Proj_range cblinfun_apply_in_image)
qed

lemma exec_chain:
  fixes p :: \<open>('m,'xx,'yy::ab_group_add) program\<close> and I :: \<open>nat \<Rightarrow> 'm ell2 ccsubspace\<close>
  assumes step: \<open>\<And>j v. j < length p \<Longrightarrow> v \<in> space_as_set (I j) \<Longrightarrow> exec_program_step h (p!j) v \<in> space_as_set (I (Suc j))\<close>
  assumes init: \<open>\<psi> \<in> space_as_set (I 0)\<close>
  shows \<open>exec_program h (take n p) \<psi> \<in> space_as_set (I (min n (length p)))\<close>
proof (induction n)
  case 0
  then show ?case
    using init by simp
next
  case (Suc n)
  show ?case
  proof (cases \<open>n < length p\<close>)
    case True
    have \<open>exec_program h (take (Suc n) p) \<psi> = exec_program_step h (p!n) (exec_program h (take n p) \<psi>)\<close>
      using True by (simp add: take_Suc_conv_app_nth exec_program_append)
    moreover have \<open>exec_program h (take n p) \<psi> \<in> space_as_set (I n)\<close>
      using Suc True by simp
    ultimately show ?thesis
      using step[OF True] True by simp
  next
    case False
    then show ?thesis
      using Suc by simp
  qed
qed

lemma function_oracle_zero: \<open>function_oracle (\<lambda>_. 0 :: 'yy::ab_group_add) = (id_cblinfun :: ('xx \<times> 'yy) update)\<close>
proof (rule equal_ket)
  fix z :: \<open>'xx \<times> 'yy\<close>
  show \<open>function_oracle (\<lambda>_. 0 :: 'yy) *\<^sub>V ket z = id_cblinfun *\<^sub>V ket z\<close>
    by (cases z) (simp add: function_oracle_apply)
qed

lemma clean_set: \<open>{(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)} = (-Fr) \<times> (UNIV \<times> {D. \<forall>x'\<in>Fr. D x' = None})\<close>
  by auto

lemma marked_query_avoid:
  fixes X :: \<open>'x update \<Rightarrow> 'mem update\<close> and Y :: \<open>'y update \<Rightarrow> 'mem update\<close>
    and K :: \<open>(('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) ell2 ccsubspace\<close>
    and Fr :: \<open>'x set\<close>
  assumes [register]: \<open>compatible X Y\<close>
  defines \<open>R \<equiv> (Fst \<circ> (Fst \<circ> X); (Fst \<circ> (Fst \<circ> Y); Snd))\<close>
  defines \<open>Inv \<equiv> lift_invariant (Fst \<circ> (Fst \<circ> X)) (ket_invariant (-Fr)) \<sqinter> lift_invariant Snd (ket_invariant {D. \<forall>x'\<in>Fr. D x' = None})\<close>
  assumes cK: \<open>compatible_register_invariant R K\<close>
  assumes v: \<open>v \<in> space_as_set (Inv \<sqinter> K)\<close>
  shows \<open>R query' *\<^sub>V v \<in> space_as_set (Inv \<sqinter> K)\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  have rR: \<open>register R\<close>
    unfolding R_def by simp
  have liftR: \<open>lift_invariant R (ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}) = Inv\<close>
  proof -
    have c1: \<open>compatible (Fst \<circ> (Fst \<circ> X)) (Fst \<circ> (Fst \<circ> Y); Snd)\<close>
      by simp
    have c2: \<open>compatible (Fst \<circ> (Fst \<circ> Y)) (Snd :: _ \<Rightarrow> (('mem \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
      by simp
    have top: \<open>lift_invariant (Fst \<circ> (Fst \<circ> Y)) (ket_invariant (UNIV :: 'y set)) = \<top>\<close>
      by (simp add: lift_invariant_def register_of_id)
    show ?thesis
      unfolding clean_set R_def Inv_def
      by (simp only: lift_inv_prod[OF c1] lift_inv_prod[OF c2] top inf_top_left)
  qed
  have pres: \<open>preserves (R query') (Inv \<sqinter> K) (Inv \<sqinter> K) 0\<close>
  proof (rule preserves_register[where F=R and U'=query' and K=K])
    show \<open>preserves query' (ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)})
                             (ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}) 0\<close>
      using preserves_avoid'[of Fr] by simp
    show \<open>register R\<close>
      by (rule rR)
    show \<open>compatible_register_invariant R K\<close>
      by (rule cK)
    show \<open>\<forall>\<psi>\<in>space_as_set (Inv \<sqinter> K). R query' *\<^sub>V \<psi> = R query' *\<^sub>V \<psi>\<close>
      by simp
    show \<open>lift_invariant R (ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}) \<ge> Inv \<sqinter> K\<close>
      unfolding liftR by simp
    show \<open>K \<ge> Inv \<sqinter> K\<close>
      by simp
    show \<open>lift_invariant R (ket_invariant {(x::'x, y::'y, D::'x\<rightharpoonup>'y). x \<notin> Fr \<and> (\<forall>x'\<in>Fr. D x' = None)}) \<sqinter> K \<le> Inv \<sqinter> K\<close>
      unfolding liftR by simp
  qed
  show ?thesis
    by (rule preserves0_apply[OF pres v])
qed


text \<open>Step G4a. Tools for the zero-run invariant, a set of basis states: an operator on a register the set does not
  look at keeps it, the adversary's own register is such a register, and a classical permutation that maps the set
  into itself keeps it.\<close>

lemma cri_apply:
  assumes \<open>compatible_register_invariant F I\<close> \<open>v \<in> space_as_set I\<close>
  shows \<open>F A *\<^sub>V v \<in> space_as_set I\<close>
proof -
  have v: \<open>Proj I *\<^sub>V v = v\<close>
    using assms(2) by (rule Proj_fixes_image)
  have c: \<open>Proj I o\<^sub>C\<^sub>L F A = F A o\<^sub>C\<^sub>L Proj I\<close>
    using assms(1) by (simp add: compatible_register_invariant_def)
  have \<open>F A *\<^sub>V v = (F A o\<^sub>C\<^sub>L Proj I) *\<^sub>V v\<close>
    by (simp add: v)
  also have \<open>\<dots> = Proj I *\<^sub>V (F A *\<^sub>V v)\<close>
    by (simp flip: c)
  finally have \<open>F A *\<^sub>V v = Proj I *\<^sub>V (F A *\<^sub>V v)\<close> .
  then show ?thesis
    by (metis Proj_range cblinfun_apply_in_image)
qed

lemma adv_cri:
  fixes P :: \<open>'gg \<Rightarrow> 'yy \<Rightarrow> 'dd \<Rightarrow> bool\<close>
  shows \<open>compatible_register_invariant (Fst \<circ> (Fst \<circ> Fst) :: 'aa update \<Rightarrow> _)
           (ket_invariant {(((a :: 'aa, g), y), D). P g y D})\<close>
  apply (rule compatible_register_invariant_Fst_comp, simp)
  apply (rule compatible_register_invariant_Fst_comp, simp)
  apply (rule compatible_register_invariant_Fst)
  by auto

lemma perm_keeps_set:
  fixes \<pi> :: \<open>'s \<Rightarrow> 's\<close>
  assumes inj: \<open>inj \<pi>\<close>
  assumes keep: \<open>\<And>s. s \<in> S \<Longrightarrow> \<pi> s \<in> S\<close>
  assumes v: \<open>v \<in> space_as_set (ket_invariant S)\<close>
  shows \<open>classical_operator (Some \<circ> \<pi>) *\<^sub>V v \<in> space_as_set (ket_invariant S)\<close>
proof -
  have im: \<open>classical_operator (Some \<circ> \<pi>) *\<^sub>S ket_invariant S = ket_invariant (Some -` (Some \<circ> \<pi>) ` S)\<close>
    by (rule classical_operator_ket_invariant) (use inj in \<open>auto simp: inj_map_def inj_def\<close>)
  have \<open>Some -` (Some \<circ> \<pi>) ` S \<subseteq> S\<close>
    using keep by auto
  then have le: \<open>classical_operator (Some \<circ> \<pi>) *\<^sub>S ket_invariant S \<le> ket_invariant S\<close>
    unfolding im by simp
  have \<open>classical_operator (Some \<circ> \<pi>) *\<^sub>V v \<in> space_as_set (classical_operator (Some \<circ> \<pi>) *\<^sub>S ket_invariant S)\<close>
    using v by (rule cblinfun_apply_in_image')
  then show ?thesis
    using le by (meson less_eq_ccsubspace.rep_eq subsetD)
qed


text \<open>Step G4b. The game state is laid out as (query input, query output, rest) next to the adversary's register.
  A marked query on that input keeps any predicate on (input, rest, database) that does not depend on the database
  entry at the current input.\<close>

lemma lift_top: \<open>register G \<Longrightarrow> lift_invariant G \<top> = \<top>\<close>
  by (simp add: lift_invariant_def register_of_id)

lemma game_query_keeps:
  fixes Q :: \<open>'x \<Rightarrow> 'r \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> bool\<close>
  defines \<open>S \<equiv> {(((a :: 'a, (qx :: 'x, (qy :: 'y, rest :: 'r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). Q qx rest D}\<close>
  defines \<open>X' \<equiv> (Fst \<circ> (Fst \<circ> (Snd \<circ> Fst)) :: 'x update \<Rightarrow> ((('a \<times> ('x \<times> ('y \<times> 'r))) \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
  defines \<open>Y' \<equiv> (Fst \<circ> (Fst \<circ> (Snd \<circ> (Snd \<circ> Fst))) :: 'y update \<Rightarrow> ((('a \<times> ('x \<times> ('y \<times> 'r))) \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
  assumes local: \<open>\<And>qx rest D v. Q qx rest D \<Longrightarrow> Q qx rest (D(qx := v))\<close>
  assumes v: \<open>v \<in> space_as_set (ket_invariant S)\<close>
  shows \<open>(X'; (Y'; Snd)) query' *\<^sub>V v \<in> space_as_set (ket_invariant S)\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  define K where \<open>K z = ket_invariant {(((a :: 'a, (qx :: 'x, (qy :: 'y, rest :: 'r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). qx = z \<and> Q qx rest D}\<close> for z
  have pres: \<open>preserves ((X'; (Y'; Snd)) query') (ket_invariant S) (ket_invariant S) 0\<close>
  proof (rule inv_split_reg_query_generic[where X=X' and Y=Y' and H=Snd and K=K
        and x=\<open>\<lambda>x. x\<close> and M=UNIV and ?I1.0=\<open>\<lambda>_. \<top>\<close> and ?J1.0=\<open>\<lambda>_. \<top>\<close>, OF query'_local])
    show \<open>compatible X' Y'\<close> \<open>compatible X' Snd\<close> \<open>compatible Y' Snd\<close>
      by (simp_all add: X'_def Y'_def)
    show \<open>(X';(Y';Snd)) query' = (X';(Y';Snd)) query'\<close>
      by simp
    show \<open>K z \<le> lift_invariant X' (ket_invariant {z})\<close> if \<open>z \<in> UNIV\<close> for z
      unfolding K_def X'_def
      by (simp add: lift_invariant_comp lift_Fst_ket_inv lift_Snd_ket_inv) auto
    show \<open>compatible_register_invariant Y' (K z)\<close> if \<open>z \<in> UNIV\<close> for z
      unfolding K_def Y'_def
      apply (rule compatible_register_invariant_Fst_comp, simp)
      apply (rule compatible_register_invariant_Fst_comp, simp)
      apply (rule compatible_register_invariant_Snd_comp, simp)
      apply (rule compatible_register_invariant_Snd_comp, simp)
      apply (rule compatible_register_invariant_Fst)
      by auto
    show \<open>compatible_register_invariant (Snd \<circ> function_at z) (K z)\<close> if \<open>z \<in> UNIV\<close> for z
      unfolding K_def
      apply (rule compatible_register_invariant_Snd_comp, simp)
      apply (rule compatible_register_invariant_function_at)
      using local by auto
    show \<open>ket_invariant S \<le> (SUP z\<in>UNIV. K z \<sqinter> lift_invariant (Y';Snd \<circ> function_at z) \<top>)\<close>
    proof -
      have r: \<open>register (Y';Snd \<circ> function_at z)\<close> for z
        by (simp add: Y'_def)
      have \<open>(SUP z\<in>UNIV. K z \<sqinter> lift_invariant (Y';Snd \<circ> function_at z) \<top>) = (SUP z\<in>UNIV. K z)\<close>
        by (simp add: lift_top[OF r])
      also have \<open>\<dots> = ket_invariant (\<Union>z. {(((a :: 'a, (qx :: 'x, (qy :: 'y, rest :: 'r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). qx = z \<and> Q qx rest D})\<close>
        unfolding K_def by (simp add: ket_invariant_SUP)
      finally show ?thesis
        unfolding S_def by auto
    qed
    show \<open>K z \<sqinter> lift_invariant (Y';Snd \<circ> function_at z) \<top> \<le> ket_invariant S\<close> if \<open>z \<in> UNIV\<close> for z
    proof -
      have \<open>K z \<le> ket_invariant S\<close>
        unfolding K_def S_def by auto
      then show ?thesis
        by (meson inf.coboundedI1)
    qed
    show \<open>preserves query1' \<top> \<top> 0\<close>
      by simp
    show \<open>orthogonal_spaces (K z) (K z')\<close> if \<open>z \<in> UNIV\<close> \<open>z' \<in> UNIV\<close> \<open>z \<noteq> z'\<close> for z z'
      unfolding K_def orthogonal_spaces_ket using that by auto
    show \<open>0 \<le> (0::real)\<close>
      by simp
    show \<open>finite (UNIV :: 'x set)\<close>
      by simp
  qed
  show ?thesis
    by (rule preserves0_apply[OF pres v])
qed


text \<open>Step G4c. The step kinds of the game, and the zero run keeps the predicate for every program built from them:
  the adversary's own unitaries, classical permutations of the memory that keep the predicate (ledger, wallet
  bookkeeping, routing map, requests), equality calls, and the marked query on the query register.\<close>

lemma fst_classical:
  fixes \<pi> :: \<open>'m \<Rightarrow> 'm\<close>
  assumes \<open>inj \<pi>\<close>
  shows \<open>(Fst (classical_operator (Some \<circ> \<pi>)) :: ('m \<times> 'n) update) = classical_operator (Some \<circ> (\<lambda>(m, n). (\<pi> m, n)))\<close>
proof (rule equal_ket)
  fix z :: \<open>'m \<times> 'n\<close>
  obtain m n where z: \<open>z = (m, n)\<close>
    by force
  have e1: \<open>classical_operator_exists (Some \<circ> \<pi>)\<close>
    by (rule classical_operator_exists_inj) (use assms in \<open>auto simp: inj_map_def inj_def\<close>)
  have i2: \<open>inj (\<lambda>(m :: 'm, n :: 'n). (\<pi> m, n))\<close>
    using assms by (auto simp: inj_def)
  have e2: \<open>classical_operator_exists (Some \<circ> (\<lambda>(m :: 'm, n :: 'n). (\<pi> m, n)))\<close>
    by (rule classical_operator_exists_inj) (use i2 in \<open>auto simp: inj_map_def inj_def\<close>)
  have \<open>Fst (classical_operator (Some \<circ> \<pi>)) *\<^sub>V ket (m, n) = (classical_operator (Some \<circ> \<pi>) \<otimes>\<^sub>o id_cblinfun) *\<^sub>V (ket m \<otimes>\<^sub>s ket n)\<close>
    by (simp add: Laws_Quantum.Fst_def tensor_ell2_ket)
  also have \<open>\<dots> = ket (\<pi> m) \<otimes>\<^sub>s ket n\<close>
    by (simp add: tensor_op_ell2 classical_operator_ket[OF e1])
  also have \<open>\<dots> = classical_operator (Some \<circ> (\<lambda>(m, n). (\<pi> m, n))) *\<^sub>V ket (m, n)\<close>
    by (simp add: classical_operator_ket[OF e2] tensor_ell2_ket)
  finally show \<open>Fst (classical_operator (Some \<circ> \<pi>)) *\<^sub>V ket z = classical_operator (Some \<circ> (\<lambda>(m, n). (\<pi> m, n))) *\<^sub>V ket z\<close>
    by (simp add: z)
qed

definition zstep :: \<open>('x \<Rightarrow> 'r \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> bool) \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> 'r)), 'x, 'y, 'z, 'b::ab_group_add) step2 \<Rightarrow> bool\<close> where
  \<open>zstep Inv s \<longleftrightarrow>
     (\<exists>U. s = Plain (Fst U))
   \<or> (\<exists>\<pi>. s = Plain (classical_operator (Some \<circ> \<pi>)) \<and> inj \<pi> \<and>
        (\<forall>a qx qy r D. Inv qx r D \<longrightarrow> Inv (fst (snd (\<pi> (a, (qx, (qy, r)))))) (snd (snd (snd (\<pi> (a, (qx, (qy, r))))))) D))
   \<or> (\<exists>X Y. s = QE X Y \<and> compatible X Y)
   \<or> s = QP (Snd \<circ> Fst) (Snd \<circ> (Snd \<circ> Fst))
   \<or> (\<exists>W. s = Plain W \<and>
        Fst (Fst W) o\<^sub>C\<^sub>L Proj (ket_invariant {(((a :: 'a, (qx :: 'x, (qy :: 'y, r :: 'r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). Inv qx r D})
      = Proj (ket_invariant {(((a :: 'a, (qx :: 'x, (qy :: 'y, r :: 'r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). Inv qx r D}) o\<^sub>C\<^sub>L Fst (Fst W))\<close>

theorem zero_run_inv:
  fixes p :: \<open>('a \<times> ('x \<times> ('y \<times> 'r)), 'x, 'y, 'z::finite, 'b::ab_group_add) step2 list\<close>
    and Inv :: \<open>'x \<Rightarrow> 'r \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> bool\<close>
  defines \<open>S \<equiv> {(((a :: 'a, (qx :: 'x, (qy :: 'y, r :: 'r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). Inv qx r D}\<close>
  assumes local: \<open>\<And>qx r D v. Inv qx r D \<Longrightarrow> Inv qx r (D(qx := v))\<close>
  assumes zs: \<open>list_all (zstep Inv) p\<close>
  assumes init: \<open>\<psi> \<in> space_as_set (ket_invariant S)\<close>
  shows \<open>exec_program (\<lambda>_. 0) (take n (map viewB p)) \<psi> \<in> space_as_set (ket_invariant S)\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  have step: \<open>exec_program_step (\<lambda>_. 0) (map viewB p ! j) v \<in> space_as_set (ket_invariant S)\<close>
    if j: \<open>j < length (map viewB p)\<close> and v: \<open>v \<in> space_as_set (ket_invariant S)\<close> for j v
  proof -
    have jp: \<open>j < length p\<close>
      using j by simp
    have z: \<open>zstep Inv (p!j)\<close>
      using zs jp by (simp add: list_all_length)
    have pj: \<open>map viewB p ! j = viewB (p!j)\<close>
      using jp by simp
    consider (adv) U where \<open>p!j = Plain (Fst U)\<close>
      | (perm) \<pi> where \<open>p!j = Plain (classical_operator (Some \<circ> \<pi>))\<close> \<open>inj \<pi>\<close>
          \<open>\<forall>a qx qy r D. Inv qx r D \<longrightarrow> Inv (fst (snd (\<pi> (a, (qx, (qy, r)))))) (snd (snd (snd (\<pi> (a, (qx, (qy, r))))))) D\<close>
      | (eq) X Y where \<open>p!j = QE X Y\<close> \<open>compatible X Y\<close>
      | (qp) \<open>p!j = QP (Snd \<circ> Fst) (Snd \<circ> (Snd \<circ> Fst))\<close>
      | (blind) W where \<open>p!j = Plain W\<close> \<open>Fst (Fst W) o\<^sub>C\<^sub>L Proj (ket_invariant S) = Proj (ket_invariant S) o\<^sub>C\<^sub>L Fst (Fst W)\<close>
      using z unfolding zstep_def S_def
      apply (elim disjE exE conjE)
      by assumption+
    then show ?thesis
    proof cases
      case adv
      have Seq: \<open>S = {(((a :: 'a, g), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). (\<lambda>g y D. Inv (fst g) (snd (snd g)) D) g y0 D}\<close>
        unfolding S_def by auto
      have \<open>(Fst \<circ> (Fst \<circ> Fst)) U *\<^sub>V v \<in> space_as_set (ket_invariant S)\<close>
        unfolding Seq by (rule cri_apply[OF adv_cri]) (use v Seq in simp)
      then show ?thesis
        using adv pj by simp
    next
      case perm
      define \<pi>2 where \<open>\<pi>2 = (\<lambda>((m :: 'a \<times> ('x \<times> ('y \<times> 'r)), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). ((\<pi> m, y0), D))\<close>
      have i1: \<open>inj (\<lambda>(m :: 'a \<times> ('x \<times> ('y \<times> 'r)), y0 :: 'y). (\<pi> m, y0))\<close>
        using perm(2) by (auto simp: inj_def)
      have op: \<open>Fst (Fst (classical_operator (Some \<circ> \<pi>))) = (classical_operator (Some \<circ> \<pi>2) :: ((('a \<times> ('x \<times> ('y \<times> 'r))) \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
      proof -
        have fe: \<open>(\<lambda>(m, n). ((\<pi> (fst m), snd m), n)) = \<pi>2\<close>
          by (rule ext) (auto simp: \<pi>2_def split: prod.splits)
        have \<open>Fst (Fst (classical_operator (Some \<circ> \<pi>))) = (classical_operator (Some \<circ> (\<lambda>(m, n). ((\<pi> (fst m), snd m), n))) :: ((('a \<times> ('x \<times> ('y \<times> 'r))) \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
          by (simp add: fst_classical[OF perm(2)] fst_classical[OF i1] case_prod_beta)
        then show ?thesis
          by (simp only: fe)
      qed
      have i2: \<open>inj \<pi>2\<close>
        using perm(2) by (auto simp: inj_def \<pi>2_def)
      have keep: \<open>\<pi>2 s \<in> S\<close> if \<open>s \<in> S\<close> for s
        using that perm(3) by (auto simp: S_def \<pi>2_def split: prod.splits) (metis fst_conv snd_conv)
      have \<open>classical_operator (Some \<circ> \<pi>2) *\<^sub>V v \<in> space_as_set (ket_invariant S)\<close>
        by (rule perm_keeps_set[OF i2 keep v])
      then show ?thesis
        using perm(1) pj op by simp
    next
      case eq
      have r: \<open>register (Fst \<circ> (Fst \<circ> X); Fst \<circ> (Fst \<circ> Y) :: _ \<Rightarrow> ((('a \<times> ('x \<times> ('y \<times> 'r))) \<times> 'y) \<times> ('x \<rightharpoonup> 'y)) update)\<close>
        using eq(2) by simp
      have \<open>exec_program_step (\<lambda>_. 0) (map viewB p ! j) v = (Fst \<circ> (Fst \<circ> X); Fst \<circ> (Fst \<circ> Y)) (function_oracle (\<lambda>_. 0)) *\<^sub>V v\<close>
        using eq(1) pj by simp
      also have \<open>\<dots> = v\<close>
        by (simp add: function_oracle_zero register_of_id[OF r])
      finally show ?thesis
        using v by simp
    next
      case qp
      have \<open>exec_program_step (\<lambda>_. 0) (map viewB p ! j) v
          = (Fst \<circ> (Fst \<circ> (Snd \<circ> Fst)); (Fst \<circ> (Fst \<circ> (Snd \<circ> (Snd \<circ> Fst))); Snd)) query' *\<^sub>V v\<close>
        using qp pj by simp
      also have \<open>\<dots> \<in> space_as_set (ket_invariant S)\<close>
        unfolding S_def by (rule game_query_keeps[where Q=Inv, OF local v[unfolded S_def]])
      finally show ?thesis .
    next
      case blind
      have fx: \<open>Proj (ket_invariant S) *\<^sub>V v = v\<close>
        using v by (rule Proj_fixes_image)
      have \<open>Fst (Fst W) *\<^sub>V v = (Fst (Fst W) o\<^sub>C\<^sub>L Proj (ket_invariant S)) *\<^sub>V v\<close>
        by (simp add: fx)
      also have \<open>\<dots> = Proj (ket_invariant S) *\<^sub>V (Fst (Fst W) *\<^sub>V v)\<close>
        by (simp only: blind(2)) simp
      finally have \<open>Fst (Fst W) *\<^sub>V v \<in> space_as_set (ket_invariant S)\<close>
        by (metis Proj_range cblinfun_apply_in_image)
      then show ?thesis
        using blind(1) pj by simp
    qed
  qed
  show ?thesis
    using exec_chain[where I=\<open>\<lambda>_. ket_invariant S\<close> and h=\<open>\<lambda>_. 0\<close>, OF step init] by simp
qed


text \<open>Step G4d. The \<open>kill\<close> hypothesis for any game program built from the step kinds: the record of each attempt sits
  in the game state, and the predicate implies ``no fresh hit for this attempt's recorded cut''.\<close>

lemma proj_ket_in:
  assumes \<open>v \<in> space_as_set (ket_invariant S)\<close>
  shows \<open>Proj (ket_invariant A) *\<^sub>V v \<in> space_as_set (ket_invariant (A \<inter> S))\<close>
proof -
  have pp: \<open>Proj (ket_invariant A) o\<^sub>C\<^sub>L Proj (ket_invariant S) = Proj (ket_invariant (A \<inter> S))\<close>
    by (rule equal_ket) (simp add: Proj_ket_invariant_ket)
  have \<open>Proj (ket_invariant S) *\<^sub>V v = v\<close>
    using assms by (rule Proj_fixes_image)
  then have \<open>Proj (ket_invariant A) *\<^sub>V v = Proj (ket_invariant (A \<inter> S)) *\<^sub>V v\<close>
    by (metis pp cblinfun_apply_cblinfun_compose)
  then show ?thesis
    by (metis Proj_range cblinfun_apply_in_image)
qed

lemma dist_zero_in:
  fixes w :: \<open>('m \<times> 'd) ell2\<close>
  assumes \<open>w \<in> space_as_set (ket_invariant W)\<close> \<open>\<And>m d. (m, d) \<in> W \<Longrightarrow> d \<in> G\<close>
  shows \<open>dist_inv Snd (ket_invariant G) w = 0\<close>
proof -
  have le: \<open>ket_invariant W \<le> lift_invariant Snd (ket_invariant G)\<close>
    unfolding lift_Snd_ket_inv using assms(2) by auto
  have wl: \<open>w \<in> space_as_set (lift_invariant Snd (ket_invariant G))\<close>
    using assms(1) le less_eq_ccsubspace.rep_eq by blast
  have fx: \<open>Snd (Proj (ket_invariant G)) *\<^sub>V w = w\<close>
    using wl by (metis Proj_lift_invariant Proj_fixes_image register_Snd)
  have e: \<open>Snd (Proj (- ket_invariant G)) = id_cblinfun - Snd (Proj (ket_invariant G))\<close>
    by (simp add: Proj_ortho_compl register_minus register_of_id)
  have \<open>Snd (Proj (- ket_invariant G)) *\<^sub>V w = w - Snd (Proj (ket_invariant G)) *\<^sub>V w\<close>
    unfolding e by (simp only: cblinfun.diff_left id_cblinfun.rep_eq)
  then show ?thesis
    using fx by (simp add: dist_inv_def)
qed

theorem game_kill:
  fixes p :: \<open>('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z::finite, 'b::ab_group_add) step2 list\<close>
    and Inv :: \<open>'x \<Rightarrow> ('u \<Rightarrow> 't) \<times> 'r \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> bool\<close>
    and B :: \<open>'u \<Rightarrow> 't \<Rightarrow> 'x \<Rightarrow> 'y set\<close>
    and \<psi> :: \<open>(('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) \<times> 'y) ell2\<close>
  defines \<open>S \<equiv> {(((a :: 'a, (qx :: 'x, (qy :: 'y, r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). Inv qx r D}\<close>
  defines \<open>Tall \<equiv> (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) :: ('u \<Rightarrow> 't) update \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) update)\<close>
  assumes local: \<open>\<And>qx r D v. Inv qx r D \<Longrightarrow> Inv qx r (D(qx := v))\<close>
  assumes zs: \<open>list_all (zstep Inv) p\<close>
  assumes cp: \<open>list_all contractive2 p\<close>
  assumes init: \<open>\<psi> \<otimes>\<^sub>s ket Map.empty \<in> space_as_set (ket_invariant S)\<close>
  assumes fresh: \<open>\<And>qx rec r D. Inv qx (rec, r) D \<Longrightarrow> D \<in> no_fresh_hit' (B u (rec u))\<close>
  shows \<open>dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
      (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
        exec_program_with query' (lift_program Fst (take c (map (viewA (\<lambda>_. 0)) p))) (\<psi> \<otimes>\<^sub>s ket Map.empty)) = 0\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  define v where \<open>v = exec_program (\<lambda>_. 0) (take c (map viewB p)) (\<psi> \<otimes>\<^sub>s ket Map.empty)\<close>
  have ctake: \<open>list_all contractive2 (take c p)\<close>
    using cp by (auto simp: list_all_iff dest: in_set_takeD)
  have ex: \<open>exec_program_with query' (lift_program Fst (take c (map (viewA (\<lambda>_. 0)) p))) (\<psi> \<otimes>\<^sub>s ket Map.empty) = v\<close>
    using ctake by (simp add: v_def take_map two_views)
  have vS: \<open>v \<in> space_as_set (ket_invariant S)\<close>
    unfolding v_def S_def by (rule zero_run_inv[OF local zs init[unfolded S_def]])
  define A where \<open>A = {(((a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). rec u = t}\<close>
  have P: \<open>Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) = Proj (ket_invariant A)\<close>
  proof -
    have \<open>Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t))))
        = (Fst \<circ> (Fst \<circ> (Tall \<circ> function_at u))) (Proj (ket_invariant {t}))\<close>
      by (simp add: Proj_ket_invariant_singleton)
    also have \<open>\<dots> = Proj (lift_invariant (Fst \<circ> (Fst \<circ> (Tall \<circ> function_at u))) (ket_invariant {t}))\<close>
      by (rule Proj_lift_invariant[symmetric]) (unfold Tall_def, intro register_comp, simp_all)
    also have \<open>lift_invariant (Fst \<circ> (Fst \<circ> (Tall \<circ> function_at u))) (ket_invariant {t}) = ket_invariant A\<close>
      unfolding Tall_def A_def
      by (simp add: lift_invariant_comp lift_Fst_ket_inv lift_Snd_ket_inv lift_invariant_function_at_ket_inv)
        (auto simp: set_eq_iff)
    finally show ?thesis .
  qed
  have w: \<open>Proj (ket_invariant A) *\<^sub>V v \<in> space_as_set (ket_invariant (A \<inter> S))\<close>
    by (rule proj_ket_in[OF vS])
  have \<open>dist_inv Snd (ket_invariant (no_fresh_hit' (B u t))) (Proj (ket_invariant A) *\<^sub>V v) = 0\<close>
  proof (rule dist_zero_in[OF w])
    fix m D
    assume \<open>(m, D) \<in> A \<inter> S\<close>
    then show \<open>D \<in> no_fresh_hit' (B u t)\<close>
      using fresh by (auto simp: A_def S_def)
  qed
  then show ?thesis
    by (simp only: ex P)
qed

text \<open>Step G5a. The record of attempt \<open>u\<close> as a projection on basis states, and when steps keep it or agree on it:
  adversary steps keep it, classical steps that never change \<open>rec u\<close> keep it, and two classical steps that agree on
  every state with \<open>rec u = t\<close> agree on branch \<open>t\<close> (Rule D: the reveal fires only once the cut is recorded).\<close>

lemma rec_proj:
  fixes u :: 'u and t :: 't
  defines \<open>Tall \<equiv> (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) :: ('u \<Rightarrow> 't) update \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) update)\<close>
  shows \<open>(Tall \<circ> function_at u) (selfbutter (ket t))
       = Proj (ket_invariant {(a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))). rec u = t})\<close>
proof -
  have \<open>(Tall \<circ> function_at u) (selfbutter (ket t)) = (Tall \<circ> function_at u) (Proj (ket_invariant {t}))\<close>
    by (simp add: Proj_ket_invariant_singleton)
  also have \<open>\<dots> = Proj (lift_invariant (Tall \<circ> function_at u) (ket_invariant {t}))\<close>
    by (rule Proj_lift_invariant[symmetric]) (unfold Tall_def, intro register_comp, simp_all)
  also have \<open>lift_invariant (Tall \<circ> function_at u) (ket_invariant {t})
      = ket_invariant {(a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))). rec u = t}\<close>
    unfolding Tall_def
    by (simp add: lift_invariant_comp lift_Fst_ket_inv lift_Snd_ket_inv lift_invariant_function_at_ket_inv)
      (auto simp: set_eq_iff)
  finally show ?thesis .
qed

lemma perm_comm_proj:
  fixes \<pi> :: \<open>'m \<Rightarrow> 'm\<close>
  assumes \<open>inj \<pi>\<close> \<open>\<And>m. \<pi> m \<in> A \<longleftrightarrow> m \<in> A\<close>
  shows \<open>classical_operator (Some \<circ> \<pi>) o\<^sub>C\<^sub>L Proj (ket_invariant A) = Proj (ket_invariant A) o\<^sub>C\<^sub>L classical_operator (Some \<circ> \<pi>)\<close>
proof (rule equal_ket)
  fix m
  have e: \<open>classical_operator_exists (Some \<circ> \<pi>)\<close>
    by (rule classical_operator_exists_inj) (use assms(1) in \<open>auto simp: inj_map_def inj_def\<close>)
  show \<open>(classical_operator (Some \<circ> \<pi>) o\<^sub>C\<^sub>L Proj (ket_invariant A)) *\<^sub>V ket m = (Proj (ket_invariant A) o\<^sub>C\<^sub>L classical_operator (Some \<circ> \<pi>)) *\<^sub>V ket m\<close>
    using assms(2)[of m] by (simp add: Proj_ket_invariant_ket classical_operator_ket[OF e])
qed

lemma perm_agree_proj:
  fixes \<pi>a \<pi>b :: \<open>'m \<Rightarrow> 'm\<close>
  assumes \<open>inj \<pi>a\<close> \<open>inj \<pi>b\<close> \<open>\<And>m. m \<in> A \<Longrightarrow> \<pi>a m = \<pi>b m\<close>
  shows \<open>classical_operator (Some \<circ> \<pi>a) o\<^sub>C\<^sub>L Proj (ket_invariant A) = classical_operator (Some \<circ> \<pi>b) o\<^sub>C\<^sub>L Proj (ket_invariant A)\<close>
proof (rule equal_ket)
  fix m
  have ea: \<open>classical_operator_exists (Some \<circ> \<pi>a)\<close>
    by (rule classical_operator_exists_inj) (use assms(1) in \<open>auto simp: inj_map_def inj_def\<close>)
  have eb: \<open>classical_operator_exists (Some \<circ> \<pi>b)\<close>
    by (rule classical_operator_exists_inj) (use assms(2) in \<open>auto simp: inj_map_def inj_def\<close>)
  show \<open>(classical_operator (Some \<circ> \<pi>a) o\<^sub>C\<^sub>L Proj (ket_invariant A)) *\<^sub>V ket m = (classical_operator (Some \<circ> \<pi>b) o\<^sub>C\<^sub>L Proj (ket_invariant A)) *\<^sub>V ket m\<close>
    using assms(3)[of m] by (simp add: Proj_ket_invariant_ket classical_operator_ket[OF ea] classical_operator_ket[OF eb])
qed

lemma keeps_adv:
  fixes U :: \<open>'a update\<close>
  shows \<open>keeps2 (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) \<circ> function_at u :: _ \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) update) t
           (Plain (Fst U) :: (_, 'x, 'y, 'z, 'b::ab_group_add) step2)\<close>
proof -
  have c: \<open>compatible (Fst :: 'a update \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) update) (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) \<circ> function_at u)\<close>
    by simp
  show ?thesis
    using swap_registers[OF c, of U \<open>selfbutter (ket t)\<close>] by simp
qed

lemma keeps_perm:
  fixes \<pi> :: \<open>'a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))) \<Rightarrow> 'a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))\<close>
  assumes \<open>inj \<pi>\<close> \<open>\<And>m. fst (snd (snd (snd (\<pi> m)))) u = fst (snd (snd (snd m))) u\<close>
  shows \<open>keeps2 (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) \<circ> function_at u) t
           (Plain (classical_operator (Some \<circ> \<pi>)) :: (_, 'x, 'y, 'z, 'b::ab_group_add) step2)\<close>
proof -
  have \<open>classical_operator (Some \<circ> \<pi>) o\<^sub>C\<^sub>L Proj (ket_invariant {(a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))). rec u = t})
      = Proj (ket_invariant {(a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))). rec u = t}) o\<^sub>C\<^sub>L classical_operator (Some \<circ> \<pi>)\<close>
  proof (rule perm_comm_proj[OF assms(1)])
    fix m :: \<open>'a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))\<close>
    show \<open>\<pi> m \<in> {(a, qx, qy, rec, r). rec u = t} \<longleftrightarrow> m \<in> {(a, qx, qy, rec, r). rec u = t}\<close>
      using assms(2)[of m] by (auto split: prod.splits)
  qed
  then show ?thesis
    by (simp only: keeps2.simps rec_proj)
qed


text \<open>Step G5b. The lifetime fresh-hit bound for game programs. The hypotheses \<open>keeps\<close>, \<open>indep_loc\<close> and \<open>kill\<close> of
  \<open>fresh_hit_lifetime\<close> are replaced by conditions on the kinds of steps: after a cut only steps that keep the record;
  before it, the two programs differ at most in classical steps that agree whenever the record says the cut has
  not passed (Rule D); and the zero run is built from the step kinds of G4c with a predicate that rules out fresh hits.\<close>

definition kstep :: \<open>'u \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z, 'b::ab_group_add) step2 \<Rightarrow> bool\<close> where
  \<open>kstep u s \<longleftrightarrow>
     (\<exists>U. s = Plain (Fst U))
   \<or> (\<exists>\<pi>. s = Plain (classical_operator (Some \<circ> \<pi>)) \<and> inj \<pi> \<and> (\<forall>m. fst (snd (snd (snd (\<pi> m)))) u = fst (snd (snd (snd m))) u))
   \<or> s = QP (Snd \<circ> Fst) (Snd \<circ> (Snd \<circ> Fst))\<close>

definition astep :: \<open>'u \<Rightarrow> 't \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z, 'b::ab_group_add) step2
    \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z, 'b) step2 \<Rightarrow> bool\<close> where
  \<open>astep u t sa sb \<longleftrightarrow> sa = sb
   \<or> (\<exists>\<pi>a \<pi>b. sa = Plain (classical_operator (Some \<circ> \<pi>a)) \<and> sb = Plain (classical_operator (Some \<circ> \<pi>b)) \<and> inj \<pi>a \<and> inj \<pi>b
        \<and> (\<forall>m. fst (snd (snd (snd m))) u = t \<longrightarrow> \<pi>a m = \<pi>b m))\<close>

lemma kstep_keeps:
  fixes s :: \<open>('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z, 'b::ab_group_add) step2\<close>
  assumes \<open>kstep u s\<close>
  shows \<open>keeps2 (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) \<circ> function_at u) t s\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  consider (adv) U where \<open>s = Plain (Fst U)\<close>
    | (perm) \<pi> where \<open>s = Plain (classical_operator (Some \<circ> \<pi>))\<close> \<open>inj \<pi>\<close> \<open>\<forall>m. fst (snd (snd (snd (\<pi> m)))) u = fst (snd (snd (snd m))) u\<close>
    | (qp) \<open>s = QP (Snd \<circ> Fst) (Snd \<circ> (Snd \<circ> Fst))\<close>
    using assms unfolding kstep_def
    apply (elim disjE exE conjE)
    by assumption+
  then show ?thesis
  proof cases
    case adv
    then show ?thesis
      using keeps_adv by simp
  next
    case perm
    have k: \<open>keeps2 (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) \<circ> function_at u) t
        (Plain (classical_operator (Some \<circ> \<pi>)) :: ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z, 'b) step2)\<close>
      by (rule keeps_perm[OF perm(2)]) (use perm(3) in blast)
    then show ?thesis
      using perm(1) by simp
  next
    case qp
    then show ?thesis
      by simp
  qed
qed

lemma astep_agree:
  fixes sa sb :: \<open>('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y, 'z, 'b::ab_group_add) step2\<close>
  assumes \<open>astep u t sa sb\<close>
  shows \<open>agree2 (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) \<circ> function_at u) t sa sb\<close>
proof -
  consider (same) \<open>sa = sb\<close>
    | (perm) \<pi>a \<pi>b where \<open>sa = Plain (classical_operator (Some \<circ> \<pi>a))\<close> \<open>sb = Plain (classical_operator (Some \<circ> \<pi>b))\<close>
        \<open>inj \<pi>a\<close> \<open>inj \<pi>b\<close> \<open>\<forall>m. fst (snd (snd (snd m))) u = t \<longrightarrow> \<pi>a m = \<pi>b m\<close>
    using assms unfolding astep_def
    apply (elim disjE exE conjE)
    by assumption+
  then show ?thesis
  proof cases
    case same
    then show ?thesis
      by (cases sb) simp_all
  next
    case perm
    have \<open>classical_operator (Some \<circ> \<pi>a) o\<^sub>C\<^sub>L Proj (ket_invariant {(a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))). rec u = t})
        = classical_operator (Some \<circ> \<pi>b) o\<^sub>C\<^sub>L Proj (ket_invariant {(a :: 'a, (qx :: 'x, (qy :: 'y, (rec :: 'u \<Rightarrow> 't, r :: 'r)))). rec u = t})\<close>
    proof (rule perm_agree_proj[OF perm(3) perm(4)])
      fix m :: \<open>'a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))\<close>
      assume \<open>m \<in> {(a, qx, qy, rec, r). rec u = t}\<close>
      then show \<open>\<pi>a m = \<pi>b m\<close>
        using perm(5) by (auto split: prod.splits)
    qed
    then show ?thesis
      using perm(1,2) by (simp only: agree2.simps rec_proj)
  qed
qed

theorem game_fresh_hit:
  fixes p2 :: \<open>'u::finite \<Rightarrow> ('u \<Rightarrow> 'z::finite) \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't::finite) \<times> 'r))), 'x, 'y, 'z, 'b::ab_group_add) step2 list\<close>
    and prog :: \<open>('u \<Rightarrow> 'z) \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r))), 'x, 'y) program\<close>
    and E :: \<open>'z \<Rightarrow> 'z \<Rightarrow> 'b\<close>
    and adv_output :: \<open>'x update \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) update\<close>
    and cut_at :: \<open>'u \<Rightarrow> 't \<Rightarrow> nat\<close>
    and B :: \<open>'u \<Rightarrow> 't \<Rightarrow> 'x \<Rightarrow> 'y set\<close>
    and Inv :: \<open>'u \<Rightarrow> 'x \<Rightarrow> ('u \<Rightarrow> 't) \<times> 'r \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> bool\<close>
    and q k T :: nat
  defines \<open>Tall \<equiv> (Snd \<circ> (Snd \<circ> (Snd \<circ> Fst)) :: ('u \<Rightarrow> 't) update \<Rightarrow> ('a \<times> ('x \<times> ('y \<times> (('u \<Rightarrow> 't) \<times> 'r)))) update)\<close>
  assumes vp: \<open>\<And>\<sigma>. valid_program (prog \<sigma>)\<close>
  assumes n1: \<open>norm \<psi> = 1\<close>
  assumes ca: \<open>compatible adv_output Tall\<close>
  assumes card_B: \<open>\<And>u t x. card (B u t x) \<le> k\<close>
  assumes qc: \<open>\<And>\<sigma>. query_count (prog \<sigma>) \<le> q\<close>
  assumes split: \<open>\<And>u \<sigma>. prog \<sigma> = map (viewA (E (\<sigma> u))) (p2 u \<sigma>)\<close>
  assumes indep_len: \<open>\<And>u \<sigma> s. length (p2 u (\<sigma>(u := s))) = length (p2 u \<sigma>)\<close>
  assumes indep_kind: \<open>\<And>u \<sigma> s t j. j < cut_at u t \<Longrightarrow> j < length (p2 u \<sigma>) \<Longrightarrow> astep u t (p2 u (\<sigma>(u := s)) ! j) (p2 u \<sigma> ! j)\<close>
  assumes cp: \<open>\<And>u \<sigma>. list_all contractive2 (p2 u \<sigma>)\<close>
  assumes planted: \<open>\<And>s x. x \<noteq> s \<Longrightarrow> E s x = 0\<close>
  assumes cut_le: \<open>\<And>u t \<sigma>. cut_at u t \<le> length (p2 u \<sigma>)\<close>
  assumes keep_kind: \<open>\<And>u t \<sigma> j. cut_at u t \<le> j \<Longrightarrow> j < length (p2 u \<sigma>) \<Longrightarrow> kstep u (p2 u \<sigma> ! j)\<close>
  assumes local: \<open>\<And>u qx r D v. Inv u qx r D \<Longrightarrow> Inv u qx r (D(qx := v))\<close>
  assumes zs: \<open>\<And>u \<sigma>. list_all (zstep (Inv u)) (p2 u \<sigma>)\<close>
  assumes init: \<open>\<And>u. (\<psi> \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty \<in> space_as_set
      (ket_invariant {(((a :: 'a, (qx :: 'x, (qy :: 'y, r))), y0 :: 'y), D :: 'x \<rightharpoonup> 'y). Inv u qx r D})\<close>
  assumes fresh: \<open>\<And>u qx rec r D. Inv u qx (rec, r) D \<Longrightarrow> D \<in> no_fresh_hit' (B u (rec u))\<close>
  assumes Tb: \<open>\<And>u \<sigma>. query_count (map viewB (p2 u \<sigma>)) \<le> T\<close>
  shows \<open>(\<Sum>\<sigma>\<in>UNIV. (\<Sum>h\<in>UNIV. \<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}.
            measurement_probability (adv_output;Tall) (exec_program h (prog \<sigma>) \<psi>) xf) / CARD('x \<Rightarrow> 'y)) / CARD('u \<Rightarrow> 'z)
       \<le> 12 * CARD('u) * (real T)\<^sup>2 / CARD('z) + CARD('u) * (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
proof (rule fresh_hit_lifetime[where Tall=Tall and adv_output=adv_output and ?p2.0=p2 and prog=prog and E=E
      and cut_at=cut_at and B=B and q=q and k=k and T=T])
  show \<open>valid_program (prog \<sigma>)\<close> for \<sigma>
    by (rule vp)
  show \<open>norm \<psi> = 1\<close>
    by (rule n1)
  show \<open>compatible adv_output Tall\<close>
    by (rule ca)
  show \<open>card (B u t x) \<le> k\<close> for u t x
    by (rule card_B)
  show \<open>query_count (prog \<sigma>) \<le> q\<close> for \<sigma>
    by (rule qc)
  show \<open>prog \<sigma> = map (viewA (E (\<sigma> u))) (p2 u \<sigma>)\<close> for u \<sigma>
    by (rule split)
  show \<open>length (p2 u (\<sigma>(u := s))) = length (p2 u \<sigma>)\<close> for u \<sigma> s
    by (rule indep_len)
  show \<open>agree2 (Tall \<circ> function_at u) t (p2 u (\<sigma>(u := s)) ! j) (p2 u \<sigma> ! j)\<close>
    if \<open>j < cut_at u t\<close> \<open>j < length (p2 u \<sigma>)\<close> for u \<sigma> s t j
    unfolding Tall_def by (rule astep_agree[OF indep_kind[OF that]])
  show \<open>list_all contractive2 (p2 u \<sigma>)\<close> for u \<sigma>
    by (rule cp)
  show \<open>E s x = 0\<close> if \<open>x \<noteq> s\<close> for s x
    using that by (rule planted)
  show \<open>cut_at u t \<le> length (p2 u \<sigma>)\<close> for u t \<sigma>
    by (rule cut_le)
  show \<open>keeps2 (Tall \<circ> function_at u) t (p2 u \<sigma> ! j)\<close>
    if \<open>cut_at u t \<le> j\<close> \<open>j < length (p2 u \<sigma>)\<close> for u t \<sigma> j
    unfolding Tall_def by (rule kstep_keeps[OF keep_kind[OF that]])
  show \<open>dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
      (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
        exec_program_with query' (lift_program Fst (take (cut_at u t) (map (viewA (\<lambda>_. 0)) (p2 u \<sigma>))))
          ((\<psi> \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty)) = 0\<close> for u t \<sigma>
    unfolding Tall_def
    by (rule game_kill[where Inv=\<open>Inv u\<close>, OF local zs cp init fresh])
  show \<open>query_count (map viewB (p2 u \<sigma>)) \<le> T\<close> for u \<sigma>
    by (rule Tb)
qed



text \<open>Step G3c, averaging. One oracle on real inputs plus marked indices is a pair of oracles, and the real oracle is the
  routed one, so averaging the real game over its oracle is averaging the routed game over the bigger one.\<close>

lemma sum_oracle_pair:
  fixes f :: \<open>('xx + 'pp \<Rightarrow> 'yy) \<Rightarrow> 'c::comm_monoid_add\<close>
  shows \<open>(\<Sum>h\<in>UNIV. f h) = (\<Sum>G\<in>UNIV. \<Sum>P\<in>UNIV. f (case_sum G P))\<close>
proof -
  have bij: \<open>bij_betw (\<lambda>(G, P). case_sum G P) (UNIV :: (('xx \<Rightarrow> 'yy) \<times> ('pp \<Rightarrow> 'yy)) set) UNIV\<close>
    by (rule bij_betwI[where g=\<open>\<lambda>h. (h \<circ> Inl, h \<circ> Inr)\<close>])
      (auto simp: fun_eq_iff prod_eq_iff case_prod_beta split: sum.split)
  have \<open>(\<Sum>h\<in>UNIV. f h) = (\<Sum>z\<in>UNIV. f ((\<lambda>(G, P). case_sum G P) z))\<close>
    using sum.reindex_bij_betw[OF bij, of f] by simp
  also have \<open>\<dots> = (\<Sum>(G, P)\<in>UNIV \<times> UNIV. f (case_sum G P))\<close>
    by (simp add: case_prod_unfold)
  also have \<open>\<dots> = (\<Sum>G\<in>UNIV. \<Sum>P\<in>UNIV. f (case_sum G P))\<close>
    by (rule sum.cartesian_product[symmetric])
  finally show ?thesis .
qed

theorem routed_average:
  fixes mark :: \<open>'pp::finite \<Rightarrow> 'xx::finite\<close> and f :: \<open>('xx \<Rightarrow> 'yy::finite) \<Rightarrow> real\<close>
  assumes inj: \<open>inj mark\<close>
  shows \<open>(\<Sum>h\<in>(UNIV :: ('xx + 'pp \<Rightarrow> 'yy) set). f (\<lambda>x. if x \<in> range mark then h (Inr (inv mark x)) else h (Inl x)))
       = real CARD('pp \<Rightarrow> 'yy) * (\<Sum>H\<in>UNIV. f H)\<close>
proof -
  have \<open>(\<Sum>h\<in>(UNIV :: ('xx + 'pp \<Rightarrow> 'yy) set). f (\<lambda>x. if x \<in> range mark then h (Inr (inv mark x)) else h (Inl x)))
      = (\<Sum>G\<in>UNIV. \<Sum>P\<in>UNIV. f (\<lambda>x. if x \<in> range mark then P (inv mark x) else G x))\<close>
    apply (subst sum_oracle_pair)
    apply (rule sum.cong[OF refl])+
    apply (rule arg_cong[where f=f])
    by (rule ext) (simp split: sum.split)
  also have \<open>\<dots> = (\<Sum>P\<in>UNIV. \<Sum>G\<in>UNIV. f (\<lambda>x. if x \<in> range mark then P (inv mark x) else G x))\<close>
    by (rule sum.swap)
  also have \<open>\<dots> = real CARD('pp \<Rightarrow> 'yy) * (\<Sum>H\<in>UNIV. f H)\<close>
    using route_relabel[OF inj, of f] by simp
  finally show ?thesis .
qed

text \<open>Step G3c, the gadget. Memory is (input, output) \<times> (equality bit, routed input) \<times> rest. The gadget sets the
  equality bit, swaps the routed input from its rest value to the routed address, queries there, and undoes both.
  On every basis state whose equality bit is off and whose routed input is at rest it is the query to \<open>h \<circ> route\<close>.\<close>

definition eq_flip :: \<open>('xx \<Rightarrow> bool) \<Rightarrow> (('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr) \<Rightarrow> (('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr)\<close> where
  \<open>eq_flip c = (\<lambda>((x, y), (e, z), r). ((x, y), (e \<noteq> c x, z), r))\<close>

definition route_swap :: \<open>'zz \<Rightarrow> ('xx \<Rightarrow> bool \<Rightarrow> 'zz) \<Rightarrow> (('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr) \<Rightarrow> (('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr)\<close> where
  \<open>route_swap z0 g = (\<lambda>((x, y), (e, z), r). ((x, y), (e, if z = z0 then g x e else if z = g x e then z0 else z), r))\<close>

definition routed_q :: \<open>('zz \<Rightarrow> 'yy::ab_group_add) \<Rightarrow> (('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr) \<Rightarrow> (('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr)\<close> where
  \<open>routed_q h = (\<lambda>((x, y), (e, z), r). ((x, y + h z), (e, z), r))\<close>

lemma eq_flip_invol: \<open>eq_flip c (eq_flip c m) = m\<close>
  by (cases m) (auto simp: eq_flip_def)

lemma route_swap_invol: \<open>route_swap z0 g (route_swap z0 g m) = m\<close>
  by (cases m) (auto simp: route_swap_def)

lemma gadget_basis:
  fixes h :: \<open>'zz \<Rightarrow> 'yy::ab_group_add\<close>
  shows \<open>(eq_flip c \<circ> route_swap z0 g \<circ> routed_q h \<circ> route_swap z0 g \<circ> eq_flip c) ((x, y), (False, z0), r)
       = ((x, y + h (g x (c x))), (False, z0), r)\<close>
  by (auto simp: eq_flip_def route_swap_def routed_q_def)

lemma inj_invol: \<open>(\<And>m. f (f m) = m) \<Longrightarrow> inj f\<close>
  by (metis injI)

lemma inj_routed_q: \<open>inj (routed_q h)\<close>
  by (rule injI) (auto simp: routed_q_def split: prod.splits)

theorem gadget_is_routed_query:
  fixes h :: \<open>'zz \<Rightarrow> 'yy::ab_group_add\<close> and c :: \<open>'xx \<Rightarrow> bool\<close> and g :: \<open>'xx \<Rightarrow> bool \<Rightarrow> 'zz\<close> and z0 :: 'zz
  defines \<open>op f \<equiv> classical_operator (Some \<circ> f)\<close>
  defines \<open>Gd \<equiv> op (eq_flip c) o\<^sub>C\<^sub>L op (route_swap z0 g) o\<^sub>C\<^sub>L op (routed_q h) o\<^sub>C\<^sub>L op (route_swap z0 g) o\<^sub>C\<^sub>L op (eq_flip c)\<close>
  defines \<open>Rest \<equiv> ket_invariant {((x :: 'xx, y :: 'yy), (e, z), r :: 'rr). \<not> e \<and> z = z0}\<close>
  shows \<open>Gd o\<^sub>C\<^sub>L Proj Rest = (function_oracle (\<lambda>x. h (g x (c x))) \<otimes>\<^sub>o id_cblinfun) o\<^sub>C\<^sub>L Proj Rest\<close>
proof (rule equal_ket)
  fix m :: \<open>('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr\<close>
  obtain x y e z r where m: \<open>m = ((x, y), (e, z), r)\<close>
    by (metis prod.collapse)
  have ex: \<open>classical_operator_exists (Some \<circ> f)\<close> if \<open>inj f\<close> for f :: \<open>('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr \<Rightarrow> _\<close>
    by (rule classical_operator_exists_inj) (use that in \<open>auto simp: inj_map_def inj_def\<close>)
  have opk: \<open>op f *\<^sub>V ket w = ket (f w)\<close> if \<open>inj f\<close> for f w
    unfolding op_def by (simp add: classical_operator_ket[OF ex[OF that]])
  have i1: \<open>inj (eq_flip c :: ('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr \<Rightarrow> _)\<close>
    by (rule inj_invol) (rule eq_flip_invol)
  have i2: \<open>inj (route_swap z0 g :: ('xx \<times> 'yy) \<times> (bool \<times> 'zz) \<times> 'rr \<Rightarrow> _)\<close>
    by (rule inj_invol) (rule route_swap_invol)
  have pk: \<open>Proj Rest *\<^sub>V ket m = (if \<not> e \<and> z = z0 then ket m else 0)\<close>
    unfolding Rest_def by (simp add: Proj_ket_invariant_ket m)
  show \<open>(Gd o\<^sub>C\<^sub>L Proj Rest) *\<^sub>V ket m = ((function_oracle (\<lambda>x. h (g x (c x))) \<otimes>\<^sub>o id_cblinfun) o\<^sub>C\<^sub>L Proj Rest) *\<^sub>V ket m\<close>
  proof (cases \<open>\<not> e \<and> z = z0\<close>)
    case True
    then have me: \<open>m = ((x, y), (False, z0), r)\<close>
      using m by simp
    have fo: \<open>function_oracle (\<lambda>x. h (g x (c x))) *\<^sub>V (ket x \<otimes>\<^sub>s ket y) = ket x \<otimes>\<^sub>s ket (y + h (g x (c x)))\<close>
      by (simp add: tensor_ell2_ket function_oracle_apply)
    have \<open>Gd *\<^sub>V ket m = ket ((x, y + h (g x (c x))), (False, z0), r)\<close>
      unfolding Gd_def using gadget_basis[of c z0 g h x y r]
      by (simp add: me opk[OF i1] opk[OF i2] opk[OF inj_routed_q])
    moreover have \<open>(function_oracle (\<lambda>x. h (g x (c x))) \<otimes>\<^sub>o id_cblinfun) *\<^sub>V ket m = ket ((x, y + h (g x (c x))), (False, z0), r)\<close>
      by (simp add: me tensor_ell2_ket[symmetric] tensor_op_ell2 fo)
    ultimately show ?thesis
      using True pk by (simp del: function_oracle_apply)
  next
    case False
    have z: \<open>Proj Rest *\<^sub>V ket m = 0\<close>
      using pk by (simp only: if_not_P[OF False])
    show ?thesis
      by (simp add: z)
  qed
qed


text \<open>Step G3c, run for run. Two lists of operators that agree on a subspace, the second keeping it, give the same
  run from any start in it. With the gadget lemma this swaps every query for its gadget: the gadget leaves the
  equality bit and the routed input at rest, and no other step touches them.\<close>

definition run_ops :: \<open>('s ell2 \<Rightarrow>\<^sub>C\<^sub>L 's ell2) list \<Rightarrow> 's ell2 \<Rightarrow> 's ell2\<close> where
  \<open>run_ops Us \<psi> = fold (\<lambda>U v. U *\<^sub>V v) Us \<psi>\<close>

lemma run_ops_subst:
  assumes \<open>list_all2 (\<lambda>A B. \<forall>v\<in>space_as_set S. A *\<^sub>V v = B *\<^sub>V v \<and> B *\<^sub>V v \<in> space_as_set S) As Bs\<close>
    and \<open>\<psi> \<in> space_as_set S\<close>
  shows \<open>run_ops As \<psi> = run_ops Bs \<psi> \<and> run_ops Bs \<psi> \<in> space_as_set S\<close>
  using assms
proof (induction As Bs arbitrary: \<psi> rule: list_all2_induct)
  case Nil
  then show ?case
    by (simp add: run_ops_def)
next
  case (Cons A As B Bs)
  have e: \<open>A *\<^sub>V \<psi> = B *\<^sub>V \<psi>\<close> and s: \<open>B *\<^sub>V \<psi> \<in> space_as_set S\<close>
    using Cons.hyps(1) Cons.prems by blast+
  have \<open>run_ops (A # As) \<psi> = run_ops As (B *\<^sub>V \<psi>)\<close>
    by (simp add: run_ops_def e)
  moreover have \<open>run_ops (B # Bs) \<psi> = run_ops Bs (B *\<^sub>V \<psi>)\<close>
    by (simp add: run_ops_def)
  ultimately show ?case
    using Cons.IH[OF s] by simp
qed

lemma agree_on_from_proj:
  assumes \<open>A o\<^sub>C\<^sub>L Proj S = B o\<^sub>C\<^sub>L Proj S\<close> \<open>v \<in> space_as_set S\<close>
  shows \<open>A *\<^sub>V v = B *\<^sub>V v\<close>
proof -
  have \<open>Proj S *\<^sub>V v = v\<close>
    using assms(2) by (simp add: Proj_fixes_image)
  then show ?thesis
    using arg_cong[OF assms(1), of \<open>\<lambda>X. X *\<^sub>V v\<close>] by (simp add: cblinfun_apply_cblinfun_compose)
qed


text \<open>Step G3c, assembled. If the routed game accepts at \<open>h\<close> exactly when the real game accepts at \<open>h \<circ> route\<close>
  (the gadget lemma with \<open>run_ops_subst\<close>), the two games have the same average acceptance.\<close>

lemma route_as_gadget:
  fixes mark :: \<open>'pp \<Rightarrow> 'xx\<close> and h :: \<open>'xx + 'pp \<Rightarrow> 'yy\<close>
  defines \<open>c \<equiv> (\<lambda>x. x \<in> range mark)\<close>
  defines \<open>g \<equiv> (\<lambda>x b. if b then Inr (inv mark x) else Inl x)\<close>
  shows \<open>(\<lambda>x. h (g x (c x))) = (\<lambda>x. if x \<in> range mark then h (Inr (inv mark x)) else h (Inl x))\<close>
  by (simp add: c_def g_def fun_eq_iff)

theorem real_is_routed_on_average:
  fixes mark :: \<open>'pp::finite \<Rightarrow> 'xx::finite\<close>
    and Acc :: \<open>('xx \<Rightarrow> 'yy::finite) \<Rightarrow> real\<close> and AccR :: \<open>('xx + 'pp \<Rightarrow> 'yy) \<Rightarrow> real\<close>
  assumes inj: \<open>inj mark\<close>
  assumes same: \<open>\<And>h. AccR h = Acc (\<lambda>x. if x \<in> range mark then h (Inr (inv mark x)) else h (Inl x))\<close>
  shows \<open>(\<Sum>h\<in>UNIV. AccR h) / CARD('xx + 'pp \<Rightarrow> 'yy) = (\<Sum>H\<in>UNIV. Acc H) / CARD('xx \<Rightarrow> 'yy)\<close>
proof -
  have s: \<open>(\<Sum>h\<in>UNIV. AccR h) = real CARD('pp \<Rightarrow> 'yy) * (\<Sum>H\<in>UNIV. Acc H)\<close>
    unfolding same by (rule routed_average[OF inj])
  have c: \<open>real CARD('xx + 'pp \<Rightarrow> 'yy) = real CARD('xx \<Rightarrow> 'yy) * real CARD('pp \<Rightarrow> 'yy)\<close>
    by (simp add: card_fun card_UNIV_sum power_add)
  have p: \<open>real CARD('pp \<Rightarrow> 'yy) > 0\<close>
    by (simp add: card_fun)
  show ?thesis
    unfolding s c using p by (simp add: field_simps)
qed

end (* context compressed_oracle *)

end
