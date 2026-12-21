theory Liveness
  imports Main
begin

text \<open>Theorems 2 and 3 of the paper: completion timing and the cost of freezing. These are classical. The protocol
  facts they rest on (ledger liveness, Rule D, sequential attempts, a deposit per commitment) are the hypotheses; the
  conclusions follow by the arithmetic checked here.\<close>

section \<open>Deposits\<close>

definition deposit :: \<open>nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close> where
  \<open>deposit d0 g c j = d0 * 2 ^ min (j div g) c\<close>

lemma sum_add_split: \<open>(\<Sum>j<a + b. f j) = (\<Sum>j<a. f j) + (\<Sum>i<b. f (a + i))\<close> for f :: \<open>nat \<Rightarrow> 'a::comm_monoid_add\<close>
  by (induction b) (simp_all add: add.assoc)

lemma deposit_block:
  assumes \<open>g > 0\<close> \<open>k \<le> c\<close> \<open>i < g\<close>
  shows \<open>deposit d0 g c (g * k + i) = d0 * 2 ^ k\<close>
proof -
  have \<open>(g * k + i) div g = k\<close>
    using assms by simp
  then show ?thesis
    using assms by (simp add: deposit_def)
qed

lemma deposit_blocks:
  assumes \<open>g > 0\<close> \<open>n \<le> c + 1\<close>
  shows \<open>(\<Sum>j<g * n. deposit d0 g c j) + d0 * g = d0 * g * 2 ^ n\<close>
  using assms(2)
proof (induction n)
  case 0
  then show ?case
    by simp
next
  case (Suc n)
  then have n: \<open>n \<le> c\<close>
    by simp
  have blk: \<open>(\<Sum>i<g. deposit d0 g c (g * n + i)) = g * (d0 * 2 ^ n)\<close>
    using deposit_block[OF assms(1) n] by simp
  have gs: \<open>g * Suc n = g * n + g\<close>
    by simp
  have \<open>(\<Sum>j<g * Suc n. deposit d0 g c j) = (\<Sum>j<g * n. deposit d0 g c j) + (\<Sum>i<g. deposit d0 g c (g * n + i))\<close>
    unfolding gs by (rule sum_add_split)
  then show ?case
    using Suc.IH n blk by (simp add: algebra_simps)
qed

lemma deposit_tail:
  assumes \<open>g > 0\<close> \<open>g * (c + 1) \<le> j\<close>
  shows \<open>deposit d0 g c j = d0 * 2 ^ c\<close>
proof -
  have \<open>c + 1 \<le> j div g\<close>
    using div_le_mono[OF assms(2), of g] assms(1) by simp
  then show ?thesis
    by (simp add: deposit_def)
qed

theorem deposit_closed_form:
  assumes \<open>g > 0\<close> \<open>g * (c + 1) \<le> A\<close>
  shows \<open>(\<Sum>j<A. deposit d0 g c j) = d0 * (g * (2 ^ (c + 1) - 1) + 2 ^ c * (A - g * (c + 1)))\<close>
proof -
  define r where \<open>r = A - g * (c + 1)\<close>
  have A: \<open>A = g * (c + 1) + r\<close>
    using assms(2) by (simp add: r_def)
  have t: \<open>deposit d0 g c (g * (c + 1) + i) = d0 * 2 ^ c\<close> for i
    by (rule deposit_tail[OF assms(1)]) simp
  have tail: \<open>(\<Sum>i<r. deposit d0 g c (g * (c + 1) + i)) = r * (d0 * 2 ^ c)\<close>
  proof -
    have \<open>(\<Sum>i<r. deposit d0 g c (g * (c + 1) + i)) = (\<Sum>i<r. d0 * 2 ^ c)\<close>
      by (intro sum.cong refl t)
    also have \<open>\<dots> = r * (d0 * 2 ^ c)\<close>
      by simp
    finally show ?thesis .
  qed
  have head: \<open>(\<Sum>j<g * (c + 1). deposit d0 g c j) + d0 * g = d0 * g * 2 ^ (c + 1)\<close>
    by (rule deposit_blocks[OF assms(1)]) simp
  have sum: \<open>(\<Sum>j<A. deposit d0 g c j) = (\<Sum>j<g * (c + 1). deposit d0 g c j) + r * (d0 * 2 ^ c)\<close>
    unfolding A sum_add_split tail by (rule refl)
  have ge: \<open>d0 * g \<le> d0 * g * 2 ^ (c + 1)\<close>
    by simp
  have \<open>(\<Sum>j<A. deposit d0 g c j) = d0 * g * 2 ^ (c + 1) - d0 * g + r * (d0 * 2 ^ c)\<close>
    using sum head by linarith
  also have \<open>\<dots> = d0 * (g * (2 ^ (c + 1) - 1) + 2 ^ c * r)\<close>
    using ge by (simp add: algebra_simps diff_mult_distrib2)
  finally show ?thesis
    by (simp add: r_def)
qed

text \<open>The paper's figures: \<open>A = 2\<^sup>1\<^sup>6\<close>, \<open>g = 256\<close>, \<open>c = 10\<close>, deposits counted in units of \<open>d0\<close> (0.001 SOL).\<close>

corollary deposit_paper_figure: \<open>(\<Sum>j<65536. deposit 1 256 10 j) = 64749312\<close>
  by (subst deposit_closed_form) simp_all

section \<open>Freezing\<close>

theorem freezing_cost:
  fixes cost :: \<open>nat \<Rightarrow> nat\<close>
  assumes \<open>\<And>j. j < A \<Longrightarrow> m * deposit d0 g c j \<le> cost j\<close>
  shows \<open>m * (\<Sum>j<A. deposit d0 g c j) \<le> (\<Sum>j<A. cost j)\<close>
proof -
  have \<open>(\<Sum>j<A. m * deposit d0 g c j) \<le> (\<Sum>j<A. cost j)\<close>
    by (rule sum_mono) (simp add: assms)
  then show ?thesis
    by (simp add: sum_distrib_left)
qed

theorem freezing_time:
  fixes s :: \<open>nat \<Rightarrow> nat\<close>
  assumes \<open>\<And>j. j < A \<Longrightarrow> s j + W \<le> s (Suc j)\<close>
  shows \<open>s 0 + A * W \<le> s A\<close>
  using assms
proof (induction A)
  case 0
  then show ?case
    by simp
next
  case (Suc A)
  then have \<open>s 0 + A * W \<le> s A\<close> and \<open>s A + W \<le> s (Suc A)\<close>
    by simp_all
  then show ?case
    by simp
qed

section \<open>Completion\<close>

text \<open>Theorem 2's timing. The window opens at \<open>op\<close> and closes at \<open>d = op + D_com\<close>. The owner's commitment is
  included by \<open>op + \<Delta>_obs + \<Delta>_inc\<close>; Rule D releases the reveal once slot \<open>d\<close> is final, by \<open>d + \<Delta>_fin\<close>, and it is
  included within \<open>\<Delta>_inc\<close> more and one slot of rounding, strictly after \<open>d\<close>. Under the window conditions the
  commitment is admitted before the close and the reveal lands in the reveal phase.\<close>

theorem completion_timing:
  fixes op D_obs D_inc D_fin D_com D_rev t_c t_r :: nat
  assumes win_com: \<open>D_obs + D_inc + 1 \<le> D_com\<close>
  assumes win_rev: \<open>D_fin + D_inc + 1 \<le> D_rev\<close>
  assumes commit: \<open>t_c \<le> op + D_obs + D_inc\<close>
  assumes reveal: \<open>t_r \<le> op + D_com + D_fin + D_inc + 1\<close> and after: \<open>op + D_com < t_r\<close>
  shows \<open>t_c < op + D_com\<close> and \<open>op + D_com < t_r \<and> t_r \<le> op + D_com + D_rev\<close>
  using assms by linarith+

end
