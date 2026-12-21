theory Routing
  imports Exposure_Bridge
begin

text \<open>Routing is a relabelling of truth tables (Lie and Marsh, proof of Lemma 2). For a fixed planted secret, the
  marked slice of the oracle answers from an independent table \<open>P\<close>, and every other input from \<open>G\<close>. The map from
  \<open>(P, G)\<close> to the routed oracle and the unused marked part of \<open>G\<close> is a bijection, so averaging any quantity over the
  routed oracle is the same as averaging it over a uniform oracle.\<close>

lemma route_relabel:
  fixes mark :: \<open>'p::finite \<Rightarrow> 'x::finite\<close>
    and f :: \<open>('x \<Rightarrow> 'y::finite) \<Rightarrow> real\<close>
  assumes inj: \<open>inj mark\<close>
  defines \<open>route \<equiv> \<lambda>(P :: 'p \<Rightarrow> 'y) (G :: 'x \<Rightarrow> 'y) x. if x \<in> range mark then P (inv mark x) else G x\<close>
  shows \<open>(\<Sum>P\<in>UNIV. \<Sum>G\<in>UNIV. f (route P G)) = real CARD('p \<Rightarrow> 'y) * (\<Sum>H\<in>UNIV. f H)\<close>
proof -
  define \<phi> where \<open>\<phi> = (\<lambda>(P, G). (route P G, G \<circ> mark))\<close>
  define \<rho> :: \<open>('x \<Rightarrow> 'y) \<times> ('p \<Rightarrow> 'y) \<Rightarrow> ('p \<Rightarrow> 'y) \<times> ('x \<Rightarrow> 'y)\<close>
    where \<open>\<rho> = (\<lambda>(H, R). (H \<circ> mark, \<lambda>x. if x \<in> range mark then R (inv mark x) else H x))\<close>
  have bij: \<open>bij_betw \<phi> (UNIV :: (('p \<Rightarrow> 'y) \<times> ('x \<Rightarrow> 'y)) set) UNIV\<close>
  proof (rule bij_betw_byWitness[where f'=\<rho>])
    show \<open>\<forall>a\<in>UNIV. \<rho> (\<phi> a) = a\<close>
    proof
      fix a :: \<open>('p \<Rightarrow> 'y) \<times> ('x \<Rightarrow> 'y)\<close>
      obtain P G where a: \<open>a = (P, G)\<close>
        by force
      have \<open>route P G \<circ> mark = P\<close>
        by (rule ext) (simp add: route_def inv_f_f[OF inj])
      moreover have \<open>(\<lambda>x. if x \<in> range mark then (G \<circ> mark) (inv mark x) else route P G x) = G\<close>
        by (rule ext) (auto simp: route_def f_inv_into_f)
      ultimately show \<open>\<rho> (\<phi> a) = a\<close>
        by (simp add: a \<phi>_def \<rho>_def)
    qed
    show \<open>\<forall>a'\<in>UNIV. \<phi> (\<rho> a') = a'\<close>
    proof
      fix a' :: \<open>('x \<Rightarrow> 'y) \<times> ('p \<Rightarrow> 'y)\<close>
      obtain H R where a': \<open>a' = (H, R)\<close>
        by force
      have \<open>route (H \<circ> mark) (\<lambda>x. if x \<in> range mark then R (inv mark x) else H x) = H\<close>
        by (rule ext) (auto simp: route_def f_inv_into_f)
      moreover have \<open>(\<lambda>x. if x \<in> range mark then R (inv mark x) else H x) \<circ> mark = R\<close>
        by (rule ext) (simp add: inv_f_f[OF inj])
      ultimately show \<open>\<phi> (\<rho> a') = a'\<close>
        by (simp add: a' \<phi>_def \<rho>_def)
    qed
  qed auto
  have \<open>(\<Sum>P\<in>UNIV. \<Sum>G\<in>UNIV. f (route P G)) = (\<Sum>z\<in>UNIV. f (fst (\<phi> z)))\<close>
    by (simp add: sum.cartesian_product \<phi>_def case_prod_beta UNIV_Times_UNIV[symmetric] del: UNIV_Times_UNIV)
  also have \<open>\<dots> = (\<Sum>w\<in>(UNIV :: (('x \<Rightarrow> 'y) \<times> ('p \<Rightarrow> 'y)) set). f (fst w))\<close>
    using sum.reindex_bij_betw[OF bij, of \<open>\<lambda>w. f (fst w)\<close>] by simp
  also have \<open>\<dots> = (\<Sum>H\<in>UNIV. \<Sum>R\<in>(UNIV :: ('p \<Rightarrow> 'y) set). f H)\<close>
    by (subst sum.cartesian_product) (simp add: case_prod_beta)
  also have \<open>\<dots> = real CARD('p \<Rightarrow> 'y) * (\<Sum>H\<in>UNIV. f H)\<close>
    by (simp add: sum_distrib_left)
  finally show ?thesis .
qed

corollary route_average:
  fixes mark :: \<open>'p::finite \<Rightarrow> 'x::finite\<close>
    and f :: \<open>('x \<Rightarrow> 'y::finite) \<Rightarrow> real\<close>
  assumes \<open>inj mark\<close>
  shows \<open>(\<Sum>P\<in>UNIV. \<Sum>G\<in>UNIV. f (\<lambda>x. if x \<in> range mark then P (inv mark x) else G x)) / (CARD('p \<Rightarrow> 'y) * CARD('x \<Rightarrow> 'y))
       = (\<Sum>H\<in>UNIV. f H) / CARD('x \<Rightarrow> 'y)\<close>
  using route_relabel[OF assms, of f] by simp

context compressed_oracle begin

text \<open>An alternative head preimage (Lie and Marsh, Lemma 2, second part). Off the planted point the head oracle is
  uniform and independent of the public head, and the planted point is excluded from the target. Searching for a
  match is a target search whose cut is the start of the run, where the database is empty, so the bad norm at the cut
  is zero and only the search term remains.\<close>

corollary alt_head_search:
  fixes program :: \<open>('mem, 'x, 'y) program\<close>
    and adv_output :: \<open>'x update \<Rightarrow> 'mem update\<close>
    and T :: \<open>'t::finite update \<Rightarrow> 'mem update\<close>
    and B :: \<open>'t \<Rightarrow> 'x \<Rightarrow> 'y set\<close>
  assumes vp: \<open>valid_program program\<close>
  assumes n1: \<open>norm initial_state = 1\<close>
  assumes c: \<open>compatible adv_output T\<close>
  assumes card_B: \<open>\<And>t x. card (B t x) \<le> k\<close>
  assumes keeps: \<open>\<And>t j. j < length program \<Longrightarrow> step_keeps T t (program ! j)\<close>
  shows \<open>(\<Sum>h\<in>UNIV. \<Sum>xt\<in>{(x,t). h x \<in> B t x}. measurement_probability (adv_output;T) (exec_program h program initial_state) xt) / CARD('x \<Rightarrow> 'y)
       \<le> ((5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close>
proof -
  have z: \<open>dist_inv Snd (ket_invariant (no_fresh_hit' (B t)))
      (Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V exec_program_with query' (lift_program Fst (take 0 program))
        ((initial_state \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty)) = 0\<close> for t
  proof -
    have e: \<open>Proj (- ket_invariant (no_fresh_hit' (B t))) *\<^sub>V ket (Map.empty :: 'x \<rightharpoonup> 'y) = 0\<close>
      by (simp add: ket_invariant_compl[symmetric] Proj_ket_invariant_ket no_fresh_hit'_def)
    show ?thesis
      by (simp add: dist_inv_def exec_program_with_def lift_program_def Fst_def Snd_def tensor_op_ell2 e)
  qed
  have \<open>(\<Sum>h\<in>UNIV. \<Sum>xt\<in>{(x,t). h x \<in> B t x}. measurement_probability (adv_output;T) (exec_program h program initial_state) xt) / CARD('x \<Rightarrow> 'y)
      \<le> (L2_set (\<lambda>t. dist_inv Snd (ket_invariant (no_fresh_hit' (B t)))
            (Fst (Fst (T (selfbutter (ket t)))) *\<^sub>V exec_program_with query' (lift_program Fst (take 0 program))
              ((initial_state \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty))) UNIV
          + (5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close>
    by (rule stopped_target_search[where cut_at=\<open>\<lambda>_. 0\<close>, OF vp n1 c card_B]) (simp_all add: keeps)
  also have \<open>\<dots> = ((5 * (real (query_count program) + 1) * sqrt k + 6) / sqrt N)\<^sup>2\<close>
    by (simp only: z) (simp add: L2_set_def)
  finally show ?thesis .
qed

end (* context compressed_oracle *)

end
