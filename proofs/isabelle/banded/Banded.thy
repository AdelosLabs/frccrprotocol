theory Banded
  imports Main
begin

text \<open>
  The Merkle half of Lemma c for the banded tree (docs/SKEWED-TREE.md, crates/frccr-core/src/banded.rs).
  Band b holds attempts 2^b - 1 + k for k < 2^b under a complete tree of height b. Spine node S_c joins band c's
  root T_c to S_(c+1); S_n is the leaf of the last attempt 2^n - 1, and S_0 is the cell root.
  As in Events.thy the encodings are injective and nothing is probabilistic: the statements hold for any H2 and any
  run. The verifier's path length is fixed by j (the program checks it before hashing), so the recomputation below
  takes exactly the siblings that length gives.
\<close>

locale banded =
  fixes H2 :: \<open>'i \<Rightarrow> 'd\<close>
    and leaf_in :: \<open>'c \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'i\<close>
    and bnode_in :: \<open>'c \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'i\<close>
    and spine_in :: \<open>'c \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'i\<close>
  assumes leaf_inj: \<open>leaf_in c j h = leaf_in c j h' \<Longrightarrow> h = h'\<close>
    and bnode_inj: \<open>bnode_in c b l p x y = bnode_in c b l p x' y' \<Longrightarrow> x = x' \<and> y = y'\<close>
    and spine_inj: \<open>spine_in c b t s = spine_in c b t' s' \<Longrightarrow> t = t' \<and> s = s'\<close>
begin

definition H2_collision :: bool where
  \<open>H2_collision \<longleftrightarrow> (\<exists>x y. x \<noteq> y \<and> H2 x = H2 y)\<close>

subsection \<open>The honest tree\<close>

text \<open>Band b's node at level l, index q (level 0 = leaves). Leaves bind the global attempt index.\<close>
fun bt :: \<open>'c \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd\<close> where
  \<open>bt c hs b 0 q = H2 (leaf_in c (2 ^ b - 1 + q) (hs (2 ^ b - 1 + q)))\<close>
| \<open>bt c hs b (Suc l) p = H2 (bnode_in c b l p (bt c hs b l (2 * p)) (bt c hs b l (2 * p + 1)))\<close>

text \<open>The spine counted from the bottom: S_at n d is S_(n - d), so S_at n n is the cell root.\<close>
fun S_at :: \<open>'c \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd\<close> where
  \<open>S_at c hs n 0 = H2 (leaf_in c (2 ^ n - 1) (hs (2 ^ n - 1)))\<close>
| \<open>S_at c hs n (Suc d) = H2 (spine_in c (n - Suc d) (bt c hs (n - Suc d) (n - Suc d) 0) (S_at c hs n d))\<close>

subsection \<open>The verifier\<close>

text \<open>Inside band b, for in-band index k and claimed head h: the input at each level, as banded::root_from_path
  computes it. The node at level l + 1 sits at k div 2^(l+1); the parity at level l says which side.\<close>
fun bin :: \<open>'c \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> 'i\<close> where
  \<open>bin c b k h sib 0 = leaf_in c (2 ^ b - 1 + k) h\<close>
| \<open>bin c b k h sib (Suc l) = (let p = k div 2 ^ Suc l; a = H2 (bin c b k h sib l) in
      if (k div 2 ^ l) mod 2 = 0 then bnode_in c b l p a (sib l) else bnode_in c b l p (sib l) a)\<close>

text \<open>Up the spine from band b: step 0 joins the band root to the claimed S_(b+1); step m + 1 is spine node b - m - 1.\<close>
fun vs :: \<open>'c \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> 'i\<close> where
  \<open>vs c b k h sib s_next sibt 0 = spine_in c b (H2 (bin c b k h sib b)) s_next\<close>
| \<open>vs c b k h sib s_next sibt (Suc m) = spine_in c (b - Suc m) (sibt (b - Suc m)) (H2 (vs c b k h sib s_next sibt m))\<close>

text \<open>The tail: its leaf is the bottom of the spine.\<close>
fun vt :: \<open>'c \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> 'i\<close> where
  \<open>vt c n h sibt 0 = leaf_in c (2 ^ n - 1) h\<close>
| \<open>vt c n h sibt (Suc m) = spine_in c (n - Suc m) (sibt (n - Suc m)) (H2 (vt c n h sibt m))\<close>

subsection \<open>Walking down a band\<close>

lemma pos_split:
  fixes k l :: nat
  shows \<open>k div 2 ^ l = 2 * (k div 2 ^ Suc l) + (k div 2 ^ l) mod 2\<close>
proof -
  have \<open>k div 2 ^ Suc l = (k div 2 ^ l) div 2\<close> by (simp only: power_Suc2 div_mult2_eq)
  then show ?thesis by simp
qed

lemma walk_band:
  assumes \<open>H2 (bin c b k h sib l) = bt c hs b l (k div 2 ^ l)\<close>
  shows \<open>H2_collision \<or> h = hs (2 ^ b - 1 + k)\<close>
  using assms
proof (induction l)
  case 0
  then have \<open>H2 (leaf_in c (2 ^ b - 1 + k) h) = H2 (leaf_in c (2 ^ b - 1 + k) (hs (2 ^ b - 1 + k)))\<close> by simp
  then show ?case unfolding H2_collision_def using leaf_inj by blast
next
  case (Suc l)
  define p where \<open>p = k div 2 ^ Suc l\<close>
  define q where \<open>q = k div 2 ^ l\<close>
  have q: \<open>q = 2 * p + q mod 2\<close> unfolding p_def q_def by (rule pos_split)
  have up: \<open>bin c b k h sib (Suc l) = (if q mod 2 = 0 then bnode_in c b l p (H2 (bin c b k h sib l)) (sib l)
      else bnode_in c b l p (sib l) (H2 (bin c b k h sib l)))\<close>
    unfolding p_def q_def by (simp only: bin.simps Let_def)
  have eqH: \<open>H2 (bin c b k h sib (Suc l)) = H2 (bnode_in c b l p (bt c hs b l (2 * p)) (bt c hs b l (2 * p + 1)))\<close>
    using Suc.prems unfolding p_def by simp
  show ?case
  proof (cases \<open>bin c b k h sib (Suc l) = bnode_in c b l p (bt c hs b l (2 * p)) (bt c hs b l (2 * p + 1))\<close>)
    case False
    then show ?thesis using eqH unfolding H2_collision_def by blast
  next
    case True
    have child: \<open>H2 (bin c b k h sib l) = bt c hs b l q\<close>
    proof (cases \<open>q mod 2 = 0\<close>)
      case even: True
      then have \<open>bnode_in c b l p (H2 (bin c b k h sib l)) (sib l) = bnode_in c b l p (bt c hs b l (2 * p)) (bt c hs b l (2 * p + 1))\<close>
        using True up by simp
      then have \<open>H2 (bin c b k h sib l) = bt c hs b l (2 * p)\<close> using bnode_inj by blast
      moreover have \<open>q = 2 * p\<close> using q even by simp
      ultimately show ?thesis by simp
    next
      case odd: False
      then have \<open>bnode_in c b l p (sib l) (H2 (bin c b k h sib l)) = bnode_in c b l p (bt c hs b l (2 * p)) (bt c hs b l (2 * p + 1))\<close>
        using True up by simp
      then have \<open>H2 (bin c b k h sib l) = bt c hs b l (2 * p + 1)\<close> using bnode_inj by blast
      moreover have \<open>q = 2 * p + 1\<close> using q odd by simp
      ultimately show ?thesis by simp
    qed
    then show ?thesis using Suc.IH unfolding q_def by blast
  qed
qed

subsection \<open>Walking down the spine\<close>

lemma spine_band:
  assumes \<open>b < n\<close> \<open>m \<le> b\<close> \<open>H2 (vs c b k h sib s_next sibt m) = S_at c hs n (n - b + m)\<close>
  shows \<open>H2_collision \<or> H2 (vs c b k h sib s_next sibt 0) = S_at c hs n (n - b)\<close>
  using assms(2,3)
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have pos: \<open>n - Suc (n - b + m) = b - Suc m\<close> using assms(1) Suc.prems(1) by simp
  have honest: \<open>S_at c hs n (n - b + Suc m) =
      H2 (spine_in c (b - Suc m) (bt c hs (b - Suc m) (b - Suc m) 0) (S_at c hs n (n - b + m)))\<close>
    using pos by simp
  have eqH: \<open>H2 (spine_in c (b - Suc m) (sibt (b - Suc m)) (H2 (vs c b k h sib s_next sibt m))) =
      H2 (spine_in c (b - Suc m) (bt c hs (b - Suc m) (b - Suc m) 0) (S_at c hs n (n - b + m)))\<close>
    using Suc.prems(2) honest by simp
  show ?case
  proof (cases \<open>spine_in c (b - Suc m) (sibt (b - Suc m)) (H2 (vs c b k h sib s_next sibt m)) =
      spine_in c (b - Suc m) (bt c hs (b - Suc m) (b - Suc m) 0) (S_at c hs n (n - b + m))\<close>)
    case False
    then show ?thesis using eqH unfolding H2_collision_def by blast
  next
    case True
    then have \<open>H2 (vs c b k h sib s_next sibt m) = S_at c hs n (n - b + m)\<close> using spine_inj by blast
    then show ?thesis using Suc.IH Suc.prems(1) by simp
  qed
qed

lemma spine_tail:
  assumes \<open>m \<le> n\<close> \<open>H2 (vt c n h sibt m) = S_at c hs n m\<close>
  shows \<open>H2_collision \<or> h = hs (2 ^ n - 1)\<close>
  using assms
proof (induction m)
  case 0
  then have \<open>H2 (leaf_in c (2 ^ n - 1) h) = H2 (leaf_in c (2 ^ n - 1) (hs (2 ^ n - 1)))\<close> by simp
  then show ?case unfolding H2_collision_def using leaf_inj by blast
next
  case (Suc m)
  have eqH: \<open>H2 (spine_in c (n - Suc m) (sibt (n - Suc m)) (H2 (vt c n h sibt m))) =
      H2 (spine_in c (n - Suc m) (bt c hs (n - Suc m) (n - Suc m) 0) (S_at c hs n m))\<close>
    using Suc.prems(2) by simp
  show ?case
  proof (cases \<open>spine_in c (n - Suc m) (sibt (n - Suc m)) (H2 (vt c n h sibt m)) =
      spine_in c (n - Suc m) (bt c hs (n - Suc m) (n - Suc m) 0) (S_at c hs n m)\<close>)
    case False
    then show ?thesis using eqH unfolding H2_collision_def by blast
  next
    case True
    then have \<open>H2 (vt c n h sibt m) = S_at c hs n m\<close> using spine_inj by blast
    then show ?thesis using Suc.IH Suc.prems(1) by simp
  qed
qed

subsection \<open>Binding\<close>

text \<open>A band attempt: a path that reaches the honest root carries the honest head, or H2 has a collision.\<close>
theorem banded_binding_band:
  assumes \<open>b < n\<close> \<open>k < 2 ^ b\<close> \<open>H2 (vs c b k h sib s_next sibt b) = S_at c hs n n\<close>
  shows \<open>H2_collision \<or> h = hs (2 ^ b - 1 + k)\<close>
proof -
  have top: \<open>H2 (vs c b k h sib s_next sibt b) = S_at c hs n (n - b + b)\<close> using assms(1,3) by simp
  have \<open>H2_collision \<or> H2 (vs c b k h sib s_next sibt 0) = S_at c hs n (n - b)\<close>
    using spine_band[OF assms(1) le_refl top] .
  moreover {
    assume at_b: \<open>H2 (vs c b k h sib s_next sibt 0) = S_at c hs n (n - b)\<close>
    have nb: \<open>n - b = Suc (n - Suc b)\<close> and pos: \<open>n - Suc (n - Suc b) = b\<close> using assms(1) by simp_all
    have \<open>H2 (spine_in c b (H2 (bin c b k h sib b)) s_next) =
        H2 (spine_in c b (bt c hs b b 0) (S_at c hs n (n - Suc b)))\<close>
      using at_b nb pos by (metis S_at.simps(2) vs.simps(1))
    then have \<open>H2_collision \<or> H2 (bin c b k h sib b) = bt c hs b b 0\<close>
      unfolding H2_collision_def using spine_inj by blast
    moreover have \<open>k div 2 ^ b = 0\<close> using assms(2) by simp
    ultimately have \<open>H2_collision \<or> h = hs (2 ^ b - 1 + k)\<close> using walk_band by (metis)
  }
  ultimately show ?thesis by blast
qed

text \<open>The tail attempt 2^n - 1.\<close>
theorem banded_binding_tail:
  assumes \<open>H2 (vt c n h sibt n) = S_at c hs n n\<close>
  shows \<open>H2_collision \<or> h = hs (2 ^ n - 1)\<close>
  using spine_tail[OF le_refl assms] .

end

subsection \<open>Broken twin: a spine that does not hash its band's root\<close>

text \<open>The binding above leans on spine_inj in its first argument. Drop the band root from the spine node and binding
  fails with no collision at all: H2 below is injective, leaves bind their head, yet a forged head reaches the honest
  root, because the spine never looks at the band it sits on.\<close>

lemma broken_twin_spine_without_band_root:
  \<open>\<exists>(H2 :: nat \<Rightarrow> nat) (leaf_in :: nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat) (spine_in :: nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat).
     inj H2 \<and> (\<forall>c j h h'. leaf_in c j h = leaf_in c j h' \<longrightarrow> h = h')
     \<and> (\<exists>h hs s. h \<noteq> hs \<and> H2 (spine_in 0 0 (H2 (leaf_in 0 0 h)) s) = H2 (spine_in 0 0 (H2 (leaf_in 0 0 hs)) s))\<close>
  by (rule exI[of _ id], rule exI[of _ \<open>\<lambda>c j h. h\<close>], rule exI[of _ \<open>\<lambda>c b t s. s\<close>]) (auto intro: exI[of _ 0] exI[of _ 1])

end
