theory Safety
  imports Routing Lifetime Branch_Local
begin

text \<open>Averaging over every attempt's secret. Summing over all secret assignments is the same as fixing the other
  attempts' secrets and summing over the one attempt's secret, once per value it can take.\<close>

lemma sum_fun_upd:
  fixes g :: \<open>('u \<Rightarrow> 'z::finite) \<Rightarrow> real\<close>
  assumes \<open>finite (UNIV :: ('u \<Rightarrow> 'z) set)\<close>
  shows \<open>(\<Sum>\<sigma>\<in>UNIV. \<Sum>s\<in>UNIV. g (\<sigma>(u := s))) = real CARD('z) * (\<Sum>\<sigma>\<in>UNIV. g \<sigma>)\<close>
proof -
  define \<phi> :: \<open>('u \<Rightarrow> 'z) \<times> 'z \<Rightarrow> ('u \<Rightarrow> 'z) \<times> 'z\<close> where \<open>\<phi> = (\<lambda>(\<sigma>, s). (\<sigma>(u := s), \<sigma> u))\<close>
  have inv: \<open>\<phi> (\<phi> a) = a\<close> for a
    by (cases a) (simp add: \<phi>_def)
  have bij: \<open>bij_betw \<phi> UNIV UNIV\<close>
    by (rule bij_betw_byWitness[where f'=\<phi>]) (simp_all add: inv)
  have \<open>(\<Sum>\<sigma>\<in>UNIV. \<Sum>s\<in>UNIV. g (\<sigma>(u := s))) = (\<Sum>z\<in>UNIV. g (fst (\<phi> z)))\<close>
    by (simp add: sum.cartesian_product \<phi>_def case_prod_beta UNIV_Times_UNIV[symmetric] del: UNIV_Times_UNIV)
  also have \<open>\<dots> = (\<Sum>w\<in>(UNIV :: (('u \<Rightarrow> 'z) \<times> 'z) set). g (fst w))\<close>
    using sum.reindex_bij_betw[OF bij, of \<open>\<lambda>w. g (fst w)\<close>] by simp
  also have \<open>\<dots> = (\<Sum>\<tau>\<in>UNIV. \<Sum>r\<in>(UNIV :: 'z set). g \<tau>)\<close>
    by (subst sum.cartesian_product) (simp add: case_prod_beta)
  also have \<open>\<dots> = real CARD('z) * (\<Sum>\<tau>\<in>UNIV. g \<tau>)\<close>
    by (simp add: sum_distrib_left)
  finally show ?thesis .
qed

context compressed_oracle begin

text \<open>The fresh hit event (Theorem 1's cases \<open>E_pre\<close> and \<open>E_post\<close>, together). The game for a secret assignment
  \<open>\<sigma>\<close> runs \<open>prog \<sigma>\<close>. Seen from attempt \<open>u\<close>, that program is a fixed two-oracle program \<open>p2 u \<sigma>\<close> in which only
  the equality calls of \<open>u\<close> read \<open>u\<close>'s secret (this is where Lemma a of the paper enters), and the run with the zero
  equality oracle has no bad entry (Lemma d). Then, averaged over uniform secrets and a uniform oracle, the
  probability of a fresh hit in any attempt is at most \<open>12 U T\<^sup>2/|S| + U (75 (q+1)\<^sup>2 k/N + 108/N)\<close>, where \<open>U\<close> counts
  attempts, \<open>T\<close> bounds one attempt's equality calls, \<open>q\<close> the oracle queries and \<open>k\<close> one attempt's target set.\<close>

theorem fresh_hit_lifetime:
  fixes p2 :: \<open>'u::finite \<Rightarrow> ('u \<Rightarrow> 'z::finite) \<Rightarrow> ('mem,'x,'y,'z,'b::ab_group_add) step2 list\<close>
    and prog :: \<open>('u \<Rightarrow> 'z) \<Rightarrow> ('mem,'x,'y) program\<close>
    and E :: \<open>'z \<Rightarrow> 'z \<Rightarrow> 'b\<close>
    and adv_output :: \<open>'x update \<Rightarrow> 'mem update\<close>
    and Tall :: \<open>('u \<Rightarrow> 't::finite) update \<Rightarrow> 'mem update\<close>
    and cut_at :: \<open>'u \<Rightarrow> 't \<Rightarrow> nat\<close>
    and B :: \<open>'u \<Rightarrow> 't \<Rightarrow> 'x \<Rightarrow> 'y set\<close>
    and q k T :: nat
  assumes vp: \<open>\<And>\<sigma>. valid_program (prog \<sigma>)\<close>
  assumes n1: \<open>norm \<psi> = 1\<close>
  assumes [register]: \<open>compatible adv_output Tall\<close>
  assumes card_B: \<open>\<And>u t x. card (B u t x) \<le> k\<close>
  assumes qc: \<open>\<And>\<sigma>. query_count (prog \<sigma>) \<le> q\<close>
  assumes split: \<open>\<And>u \<sigma>. prog \<sigma> = map (viewA (E (\<sigma> u))) (p2 u \<sigma>)\<close>
  assumes indep_len: \<open>\<And>u \<sigma> s. length (p2 u (\<sigma>(u := s))) = length (p2 u \<sigma>)\<close>
  assumes indep_loc: \<open>\<And>u \<sigma> s t j. j < cut_at u t \<Longrightarrow> j < length (p2 u \<sigma>) \<Longrightarrow>
      agree2 (Tall \<circ> function_at u) t (p2 u (\<sigma>(u := s)) ! j) (p2 u \<sigma> ! j)\<close>
  assumes cp: \<open>\<And>u \<sigma>. list_all contractive2 (p2 u \<sigma>)\<close>
  assumes planted: \<open>\<And>s x. x \<noteq> s \<Longrightarrow> E s x = 0\<close>
  assumes cut_le: \<open>\<And>u t \<sigma>. cut_at u t \<le> length (p2 u \<sigma>)\<close>
  assumes keeps: \<open>\<And>u t \<sigma> j. cut_at u t \<le> j \<Longrightarrow> j < length (p2 u \<sigma>) \<Longrightarrow> keeps2 (Tall \<circ> function_at u) t (p2 u \<sigma> ! j)\<close>
  assumes kill: \<open>\<And>u t \<sigma>. dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
      (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
        exec_program_with query' (lift_program Fst (take (cut_at u t) (map (viewA (\<lambda>_. 0)) (p2 u \<sigma>))))
          ((\<psi> \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket Map.empty)) = 0\<close>
  assumes Tb: \<open>\<And>u \<sigma>. query_count (map viewB (p2 u \<sigma>)) \<le> T\<close>
  shows \<open>(\<Sum>\<sigma>\<in>UNIV. (\<Sum>h\<in>UNIV. \<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}.
            measurement_probability (adv_output;Tall) (exec_program h (prog \<sigma>) \<psi>) xf) / CARD('x \<Rightarrow> 'y)) / CARD('u \<Rightarrow> 'z)
       \<le> 12 * CARD('u) * (real T)\<^sup>2 / CARD('z) + CARD('u) * (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
proof -
  note [[simproc del: Laws_Quantum.compatibility_warn]]
  have [register]: \<open>register Tall\<close>
    using assms(3) compatible_register2 by blast
  define \<psi>0 where \<open>\<psi>0 = (\<psi> \<otimes>\<^sub>s ket (0::'y)) \<otimes>\<^sub>s ket (Map.empty :: 'x \<rightharpoonup> 'y)\<close>
  define d where \<open>d \<sigma> u t = dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
      (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
        exec_program_with query' (lift_program Fst (take (cut_at u t) (prog \<sigma>))) \<psi>0)\<close> for \<sigma> u t
  define \<beta> where \<open>\<beta> \<sigma> u = L2_set (d \<sigma> u) UNIV\<close> for \<sigma> u
  define K0 :: real where \<open>K0 = CARD('u) * (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
  define P where \<open>P \<sigma> = (\<Sum>h\<in>UNIV. \<Sum>xf\<in>{(x,f). \<exists>u. h x \<in> B u (f u) x}.
            measurement_probability (adv_output;Tall) (exec_program h (prog \<sigma>) \<psi>) xf) / CARD('x \<Rightarrow> 'y)\<close> for \<sigma>
  have len: \<open>length (prog \<sigma>) = length (p2 u \<sigma>)\<close> for u \<sigma>
    using split[of \<sigma> u] by simp
  have keepsA: \<open>step_keeps (Tall \<circ> function_at u) t (prog \<sigma> ! j)\<close> if \<open>cut_at u t \<le> j\<close> \<open>j < length (prog \<sigma>)\<close> for \<sigma> u t j
  proof -
    have \<open>j < length (p2 u \<sigma>)\<close>
      using that len by simp
    then have \<open>prog \<sigma> ! j = viewA (E (\<sigma> u)) (p2 u \<sigma> ! j)\<close>
      using split[of \<sigma> u] by simp
    moreover have \<open>keeps2 (Tall \<circ> function_at u) t (p2 u \<sigma> ! j)\<close>
      using keeps that len by simp
    ultimately show ?thesis
      by (simp add: keeps_viewA)
  qed
  have cutA_le: \<open>cut_at u t \<le> length (prog \<sigma>)\<close> for \<sigma> u t
    using cut_le len by simp
  text \<open>Per secret assignment: lifetime accounting, split into squares.\<close>
  have life: \<open>P \<sigma> \<le> 3 * (\<Sum>u\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) + K0\<close> for \<sigma>
  proof -
    have l: \<open>P \<sigma> \<le> (\<Sum>u\<in>UNIV. (\<beta> \<sigma> u + (5 * (real (query_count (prog \<sigma>)) + 1) * sqrt k + 6) / sqrt N)\<^sup>2)\<close>
      unfolding P_def \<beta>_def d_def \<psi>0_def
      by (rule lifetime_search) (use vp n1 card_B cutA_le keepsA in auto)
    have s: \<open>P \<sigma> \<le> 3 * (\<Sum>u\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) + CARD('u) * (75 * (real (query_count (prog \<sigma>)) + 1)\<^sup>2 * k / N + 108 / N)\<close>
      by (rule lifetime_search_split[OF l])
    have m: \<open>75 * (real (query_count (prog \<sigma>)) + 1)\<^sup>2 * k / N \<le> 75 * (real q + 1)\<^sup>2 * k / N\<close>
      using qc[of \<sigma>] by (intro divide_right_mono mult_right_mono mult_left_mono power_mono) auto
    have \<open>real CARD('u) * (75 * (real (query_count (prog \<sigma>)) + 1)\<^sup>2 * k / N + 108 / N)
        \<le> real CARD('u) * (75 * (real q + 1)\<^sup>2 * k / N + 108 / N)\<close>
      using m by (intro mult_left_mono) auto
    then show ?thesis
      using s unfolding K0_def by linarith
  qed
  text \<open>Per attempt: the exposure hybrid over that attempt's secret.\<close>
  have \<beta>sq: \<open>(\<beta> \<sigma> u)\<^sup>2 = (\<Sum>t\<in>UNIV. (d \<sigma> u t)\<^sup>2)\<close> for \<sigma> u
    unfolding \<beta>_def L2_set_def by (rule real_sqrt_pow2) (rule sum_nonneg, simp)
  have expo1: \<open>(\<Sum>s\<in>UNIV. (\<beta> (\<sigma>(u := s)) u)\<^sup>2) \<le> 4 * (real T)\<^sup>2\<close> for \<sigma> u
  proof -
    have rT: \<open>register (Tall \<circ> function_at u)\<close>
      by simp
    have dloc: \<open>d (\<sigma>(u := s)) u t = dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
            (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
              exec_program_with query' (lift_program Fst (take (cut_at u t) (map (viewA (E s)) (p2 u \<sigma>)))) \<psi>0)\<close> for s t
    proof -
      have pr: \<open>prog (\<sigma>(u := s)) = map (viewA (E s)) (p2 u (\<sigma>(u := s)))\<close>
        using split[of \<open>\<sigma>(u := s)\<close> u] by simp
      have \<open>Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
              exec_program_with query' (lift_program Fst (take (cut_at u t) (map (viewA (E s)) (p2 u (\<sigma>(u := s)))))) \<psi>0
          = Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
              exec_program_with query' (lift_program Fst (take (cut_at u t) (map (viewA (E s)) (p2 u \<sigma>)))) \<psi>0\<close>
      proof (rule cut_local[OF rT])
        show \<open>list_all contractive2 (p2 u (\<sigma>(u := s)))\<close> \<open>list_all contractive2 (p2 u \<sigma>)\<close>
          by (rule cp)+
        show \<open>length (p2 u (\<sigma>(u := s))) = length (p2 u \<sigma>)\<close>
          by (rule indep_len)
        show \<open>keeps2 (Tall \<circ> function_at u) t' (p2 u (\<sigma>(u := s)) ! j)\<close>
          if \<open>cut_at u t' \<le> j\<close> \<open>j < length (p2 u (\<sigma>(u := s)))\<close> for t' j
          using keeps that by blast
        show \<open>keeps2 (Tall \<circ> function_at u) t' (p2 u \<sigma> ! j)\<close>
          if \<open>cut_at u t' \<le> j\<close> \<open>j < length (p2 u \<sigma>)\<close> for t' j
          using keeps that by blast
        show \<open>agree2 (Tall \<circ> function_at u) t' (p2 u (\<sigma>(u := s)) ! j) (p2 u \<sigma> ! j)\<close>
          if \<open>j < cut_at u t'\<close> \<open>j < length (p2 u (\<sigma>(u := s)))\<close> for t' j
          using indep_loc[of j u t' \<sigma> s] that indep_len[of u \<sigma> s] by simp
      qed
      then show ?thesis
        by (simp add: d_def pr)
    qed
    have \<open>(\<Sum>s\<in>UNIV. (\<beta> (\<sigma>(u := s)) u)\<^sup>2)
        = (\<Sum>s\<in>UNIV. \<Sum>t\<in>UNIV. (dist_inv Snd (ket_invariant (no_fresh_hit' (B u t)))
            (Fst (Fst ((Tall \<circ> function_at u) (selfbutter (ket t)))) *\<^sub>V
              exec_program_with query' (lift_program Fst (take (cut_at u t) (map (viewA (E s)) (p2 u \<sigma>)))) \<psi>0))\<^sup>2)\<close>
      by (simp add: \<beta>sq dloc)
    also have \<open>\<dots> \<le> 4 * (real (query_count (map viewB (p2 u \<sigma>))))\<^sup>2\<close>
      unfolding \<psi>0_def
      by (rule exposure_cut[where G=\<open>\<lambda>t. no_fresh_hit' (B u t)\<close> and cut_at=\<open>cut_at u\<close> and T=\<open>Tall \<circ> function_at u\<close>
            and p=\<open>p2 u \<sigma>\<close> and E=E and \<psi>=\<psi>])
        (use cp planted cut_le keeps kill n1 in auto)
    also have \<open>\<dots> \<le> 4 * (real T)\<^sup>2\<close>
      using Tb[of u \<sigma>] by simp
    finally show ?thesis .
  qed
  have expo: \<open>(\<Sum>\<sigma>\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) \<le> real CARD('u \<Rightarrow> 'z) * (4 * (real T)\<^sup>2) / CARD('z)\<close> for u
  proof -
    have \<open>real CARD('z) * (\<Sum>\<sigma>\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) = (\<Sum>\<sigma>\<in>UNIV. \<Sum>s\<in>UNIV. (\<beta> (\<sigma>(u := s)) u)\<^sup>2)\<close>
      by (rule sum_fun_upd[symmetric]) simp
    also have \<open>\<dots> \<le> (\<Sum>\<sigma>\<in>(UNIV :: ('u \<Rightarrow> 'z) set). 4 * (real T)\<^sup>2)\<close>
      by (rule sum_mono) (rule expo1)
    also have \<open>\<dots> = real CARD('u \<Rightarrow> 'z) * (4 * (real T)\<^sup>2)\<close>
      by simp
    finally have \<open>real CARD('z) * (\<Sum>\<sigma>\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) \<le> real CARD('u \<Rightarrow> 'z) * (4 * (real T)\<^sup>2)\<close> .
    then show ?thesis
      by (simp add: pos_le_divide_eq mult.commute)
  qed
  text \<open>Average over secret assignments.\<close>
  define C :: real where \<open>C = CARD('u \<Rightarrow> 'z)\<close>
  have C0: \<open>C > 0\<close>
    by (simp add: C_def)
  have \<open>(\<Sum>\<sigma>\<in>UNIV. P \<sigma>) \<le> (\<Sum>\<sigma>\<in>UNIV. 3 * (\<Sum>u\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) + K0)\<close>
    by (rule sum_mono) (rule life)
  also have \<open>\<dots> = (\<Sum>\<sigma>\<in>UNIV. 3 * (\<Sum>u\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2)) + (\<Sum>\<sigma>\<in>(UNIV :: ('u \<Rightarrow> 'z) set). K0)\<close>
    by (rule sum.distrib)
  also have \<open>\<dots> = 3 * (\<Sum>\<sigma>\<in>UNIV. \<Sum>u\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) + C * K0\<close>
    by (simp only: sum_distrib_left[symmetric] sum_constant C_def)
  also have \<open>\<dots> = 3 * (\<Sum>u\<in>UNIV. \<Sum>\<sigma>\<in>UNIV. (\<beta> \<sigma> u)\<^sup>2) + C * K0\<close>
    by (subst sum.swap) (rule refl)
  also have \<open>\<dots> \<le> 3 * (\<Sum>u\<in>(UNIV :: 'u set). C * (4 * (real T)\<^sup>2) / CARD('z)) + C * K0\<close>
    using expo by (intro add_right_mono mult_left_mono sum_mono) (simp_all add: C_def)
  also have \<open>\<dots> = C * (12 * CARD('u) * (real T)\<^sup>2 / CARD('z) + K0)\<close>
    by (simp add: algebra_simps)
  finally have \<open>(\<Sum>\<sigma>\<in>UNIV. P \<sigma>) / C \<le> 12 * CARD('u) * (real T)\<^sup>2 / CARD('z) + K0\<close>
    using C0 by (simp add: pos_divide_le_eq mult.commute)
  then show ?thesis
    by (simp add: P_def C_def K0_def)
qed

end (* context compressed_oracle *)


text \<open>Theorem 1, assembled. Each hypothesis is an instance of a checked theorem:
  \<^item> \<open>hop_key\<close>: \<open>keyed_oracle_indistinguishable\<close> (Key_Hybrid), once per honest account, summed over the hybrid;
  \<^item> \<open>hop_ledger\<close>: the classical aborts for finality, encoding, state execution and providers (EasyCrypt, \<open>proofs/ec\<close>);
  \<^item> \<open>hop_coll\<close>: \<open>collision_finding_is_hard\<close> (AFP, Unruh);
  \<^item> \<open>split\<close>: Lemmas b, c and d of the paper (a classical case split of the first unrequested acceptance);
  \<^item> \<open>alt\<close>: \<open>alt_head_search\<close> (Routing) with target sets of size one, one search for all attempts at once;
  \<^item> \<open>fresh\<close>: \<open>fresh_hit_lifetime\<close> above, with \<open>P\<close> attempts, \<open>T\<close> equality calls per attempt and \<open>M\<close> targets per attempt.
  The conclusion is the bound with our constants.\<close>

theorem frccr_safety_bound:
  fixes W0 W1 W2 W3 E_alt E_fresh d_key d_ledger d_coll :: real
    and U P Q Q2 Qh T M :: nat and Nk Ns Nh :: real
  assumes hop_key: \<open>W0 \<le> W1 + d_key\<close> and key: \<open>d_key \<le> U * (4 * Q / sqrt Nk)\<close>
  assumes hop_ledger: \<open>W1 \<le> W2 + d_ledger\<close>
  assumes hop_coll: \<open>W2 \<le> W3 + d_coll\<close> and coll: \<open>d_coll \<le> 12 * (real Q2 + 154) ^ 3 / Nh\<close>
  assumes split: \<open>W3 \<le> E_alt + E_fresh\<close>
  assumes alt: \<open>E_alt \<le> ((5 * (real Qh + 1) + 6) / sqrt Nh)\<^sup>2\<close>
  assumes fresh: \<open>E_fresh \<le> 12 * P * (real T)\<^sup>2 / Ns + P * (75 * (real Q + 1)\<^sup>2 * M / Nh + 108 / Nh)\<close>
  shows \<open>W0 \<le> d_ledger + U * (4 * Q / sqrt Nk) + 12 * (real Q2 + 154) ^ 3 / Nh + ((5 * (real Qh + 1) + 6) / sqrt Nh)\<^sup>2
           + 12 * P * (real T)\<^sup>2 / Ns + P * (75 * (real Q + 1)\<^sup>2 * M / Nh + 108 / Nh)\<close>
  using assms by linarith

end
