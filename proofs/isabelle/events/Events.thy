theory Events
  imports Main
begin

text \<open>
  Game step G6: the classical event inclusion behind Theorem 1 (the paper's Lemmas c and d and the case split).
  If the program accepts a reveal for attempt u that executes an action the owner did not request, then one of
  three events has happened, each of them bounded by a checked fact:
    (1) an alternative preimage of the attempt's head under H0 (Fact 3, exposure),
    (2) two different inputs with equal H2 outputs inside the Merkle check (Fact 4, collisions),
    (3) a fresh point, a commitment input for u with an unrequested action and u's own secret, whose H1 output
        lies in u's target set C_u (Fact 1, the event \<open>h x \<in> B u t x\<close> of \<open>fresh_hit_lifetime\<close>).
  Nothing here is probabilistic: it is a statement about any three functions and any run, so it holds for the
  random oracle in every execution. The encoding is injective, as the paper's Enc is (Section 4); that is the
  only assumption.
\<close>

locale frccr_events =
  fixes H0 H1 H2 :: \<open>'i \<Rightarrow> 'd\<close>
    and head_in :: \<open>'c \<Rightarrow> 's \<Rightarrow> 'i\<close>
    and commit_in :: \<open>'c \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> 'i\<close>
    and leaf_in :: \<open>'c \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'i\<close>
    and node_in :: \<open>'c \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'i\<close>
  assumes commit_inj: \<open>commit_in c a s = commit_in c a' s' \<Longrightarrow> a = a' \<and> s = s'\<close>
    and leaf_inj: \<open>leaf_in c j h = leaf_in c j h' \<Longrightarrow> h = h'\<close>
    and node_inj: \<open>node_in c l p x y = node_in c l p x' y' \<Longrightarrow> x = x' \<and> y = y'\<close>
begin

subsection \<open>The Merkle tree and the path check\<close>

text \<open>The honest tree over the heads \<open>hs\<close> of one cell: level 0 holds the leaves, a node at level l+1 and position
  p hashes its children at positions 2p and 2p+1, with the level and position in the input.\<close>

fun tree :: \<open>'c \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd\<close> where
  \<open>tree c hs 0 p = H2 (leaf_in c p (hs p))\<close>
| \<open>tree c hs (Suc l) p = H2 (node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1)))\<close>

text \<open>What the verifier recomputes from a head h at index j and the siblings sib: the input it hashes at each level,
  and the value. The path node at level l sits at position \<open>j div 2^l\<close>; its parity says which side it is on.\<close>

fun path_in :: \<open>'c \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> 'i\<close> where
  \<open>path_in c j h sib 0 = leaf_in c j h\<close>
| \<open>path_in c j h sib (Suc l) = (let p = j div 2 ^ Suc l; a = H2 (path_in c j h sib l) in
     if (j div 2 ^ l) mod 2 = 0 then node_in c l p a (sib l) else node_in c l p (sib l) a)\<close>

definition path_root :: \<open>'c \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> 'd\<close> where
  \<open>path_root c j h sib n = H2 (path_in c j h sib n)\<close>

text \<open>The honest input at the same place, so that the two can be compared level by level.\<close>

fun tree_in :: \<open>'c \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'i\<close> where
  \<open>tree_in c hs 0 p = leaf_in c p (hs p)\<close>
| \<open>tree_in c hs (Suc l) p = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>

lemma tree_is_H2: \<open>tree c hs l p = H2 (tree_in c hs l p)\<close>
  by (cases l) simp_all

definition H2_collision :: bool where
  \<open>H2_collision \<longleftrightarrow> (\<exists>x y. x \<noteq> y \<and> H2 x = H2 y)\<close>

lemma pos_split:
  fixes j l :: nat
  shows \<open>j div 2 ^ l = 2 * (j div 2 ^ Suc l) + (j div 2 ^ l) mod 2\<close>
proof -
  have \<open>j div 2 ^ Suc l = (j div 2 ^ l) div 2\<close>
    by (simp only: power_Suc2 div_mult2_eq)
  then show ?thesis by simp
qed

text \<open>Walking down: if the recomputed value at level l equals the honest node on the path, then either the two
  leaf inputs are equal or H2 has a collision somewhere on the way.\<close>

lemma walk_down:
  assumes \<open>H2 (path_in c j h sib l) = tree c hs l (j div 2 ^ l)\<close>
  shows \<open>H2_collision \<or> leaf_in c j h = leaf_in c j (hs j)\<close>
  using assms
proof (induction l)
  case 0
  then have \<open>H2 (leaf_in c j h) = H2 (leaf_in c j (hs j))\<close> by simp
  then show ?case unfolding H2_collision_def by blast
next
  case (Suc l)
  define p where \<open>p = j div 2 ^ Suc l\<close>
  define q where \<open>q = j div 2 ^ l\<close>
  have q: \<open>q = 2 * p + q mod 2\<close> unfolding p_def q_def by (rule pos_split)
  have up: \<open>path_in c j h sib (Suc l) = (if q mod 2 = 0 then node_in c l p (H2 (path_in c j h sib l)) (sib l)
      else node_in c l p (sib l) (H2 (path_in c j h sib l)))\<close>
    unfolding p_def q_def by (simp only: path_in.simps Let_def)
  have honest: \<open>tree c hs (Suc l) p = H2 (node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1)))\<close>
    by (simp only: tree.simps)
  have eqH: \<open>H2 (path_in c j h sib (Suc l)) = H2 (node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1)))\<close>
    using Suc.prems honest unfolding p_def by simp
  show ?case
  proof (cases \<open>path_in c j h sib (Suc l) = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>)
    case False
    then show ?thesis using eqH unfolding H2_collision_def by blast
  next
    case True
    have child: \<open>H2 (path_in c j h sib l) = tree c hs l q\<close>
    proof (cases \<open>q mod 2 = 0\<close>)
      case even: True
      have \<open>node_in c l p (H2 (path_in c j h sib l)) (sib l) = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>
        using True up even by simp
      then have \<open>H2 (path_in c j h sib l) = tree c hs l (2 * p)\<close> using node_inj by blast
      moreover have \<open>q = 2 * p\<close> using q even by simp
      ultimately show ?thesis by simp
    next
      case odd: False
      have \<open>node_in c l p (sib l) (H2 (path_in c j h sib l)) = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>
        using True up odd by simp
      then have \<open>H2 (path_in c j h sib l) = tree c hs l (2 * p + 1)\<close> using node_inj by blast
      moreover have \<open>q = 2 * p + 1\<close> using q odd by simp
      ultimately show ?thesis by simp
    qed
    then show ?thesis using Suc.IH unfolding q_def by blast
  qed
qed

text \<open>The Merkle half of Lemma c: a path that reaches the honest root from a head other than the honest one at
  that index gives an H2 collision.\<close>

theorem merkle_binding:
  assumes \<open>path_root c j h sib n = tree c hs n 0\<close>
    and \<open>j < 2 ^ n\<close>
    and \<open>h \<noteq> hs j\<close>
  shows H2_collision
proof -
  have \<open>j div 2 ^ n = 0\<close> using assms(2) by simp
  then have \<open>H2 (path_in c j h sib n) = tree c hs n (j div 2 ^ n)\<close>
    using assms(1) unfolding path_root_def by simp
  then have \<open>H2_collision \<or> leaf_in c j h = leaf_in c j (hs j)\<close> by (rule walk_down)
  then show ?thesis using assms(3) leaf_inj by blast
qed

text \<open>The tighter form. The collision found above is not an arbitrary pair: at the first level
  where the recomputed path meets the honest tree, the verifier's input differs from the honest input at the same
  level and position, and its H2 output equals the honest node there. The level and position are part of the input
  (the encoding), so the adversary must hit one fixed honest value per position: a target search over at most the
  tree's honest nodes, not a collision search. What remains for the bound is probabilistic and outside this theory:
  laying out the cut so that Fact 1 applies with those targets (docs/TIGHTNESS.md).\<close>

definition hits_honest_node :: \<open>'c \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>hits_honest_node c hs j h sib n \<longleftrightarrow> (\<exists>l\<le>n. path_in c j h sib l \<noteq> tree_in c hs l (j div 2 ^ l)
      \<and> H2 (path_in c j h sib l) = tree c hs l (j div 2 ^ l))\<close>

lemma walk_down_target:
  assumes \<open>H2 (path_in c j h sib l) = tree c hs l (j div 2 ^ l)\<close>
  shows \<open>hits_honest_node c hs j h sib l \<or> leaf_in c j h = leaf_in c j (hs j)\<close>
  using assms
proof (induction l)
  case 0
  show ?case
  proof (cases \<open>leaf_in c j h = leaf_in c j (hs j)\<close>)
    case False
    then have \<open>path_in c j h sib 0 \<noteq> tree_in c hs 0 (j div 2 ^ 0)\<close> by simp
    with "0.prems" show ?thesis unfolding hits_honest_node_def by blast
  qed simp
next
  case (Suc l)
  define p where \<open>p = j div 2 ^ Suc l\<close>
  define q where \<open>q = j div 2 ^ l\<close>
  have q: \<open>q = 2 * p + q mod 2\<close> unfolding p_def q_def by (rule pos_split)
  have up: \<open>path_in c j h sib (Suc l) = (if q mod 2 = 0 then node_in c l p (H2 (path_in c j h sib l)) (sib l)
      else node_in c l p (sib l) (H2 (path_in c j h sib l)))\<close>
    unfolding p_def q_def by (simp only: path_in.simps Let_def)
  have ti: \<open>tree_in c hs (Suc l) p = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>
    by (simp only: tree_in.simps)
  show ?case
  proof (cases \<open>path_in c j h sib (Suc l) = tree_in c hs (Suc l) p\<close>)
    case False
    then have \<open>hits_honest_node c hs j h sib (Suc l)\<close>
      using Suc.prems unfolding hits_honest_node_def p_def by blast
    then show ?thesis by blast
  next
    case True
    have child: \<open>H2 (path_in c j h sib l) = tree c hs l q\<close>
    proof (cases \<open>q mod 2 = 0\<close>)
      case even: True
      have \<open>node_in c l p (H2 (path_in c j h sib l)) (sib l) = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>
        using True up even ti by simp
      then have \<open>H2 (path_in c j h sib l) = tree c hs l (2 * p)\<close> using node_inj by blast
      moreover have \<open>q = 2 * p\<close> using q even by simp
      ultimately show ?thesis by simp
    next
      case odd: False
      have \<open>node_in c l p (sib l) (H2 (path_in c j h sib l)) = node_in c l p (tree c hs l (2 * p)) (tree c hs l (2 * p + 1))\<close>
        using True up odd ti by simp
      then have \<open>H2 (path_in c j h sib l) = tree c hs l (2 * p + 1)\<close> using node_inj by blast
      moreover have \<open>q = 2 * p + 1\<close> using q odd by simp
      ultimately show ?thesis by simp
    qed
    then have \<open>hits_honest_node c hs j h sib l \<or> leaf_in c j h = leaf_in c j (hs j)\<close>
      using Suc.IH unfolding q_def by blast
    moreover have \<open>hits_honest_node c hs j h sib l \<Longrightarrow> hits_honest_node c hs j h sib (Suc l)\<close>
      unfolding hits_honest_node_def by (meson le_SucI)
    ultimately show ?thesis by blast
  qed
qed

theorem merkle_binding_target:
  assumes \<open>path_root c j h sib n = tree c hs n 0\<close>
    and \<open>j < 2 ^ n\<close>
    and \<open>h \<noteq> hs j\<close>
  shows \<open>hits_honest_node c hs j h sib n\<close>
proof -
  have \<open>j div 2 ^ n = 0\<close> using assms(2) by simp
  then have \<open>H2 (path_in c j h sib n) = tree c hs n (j div 2 ^ n)\<close>
    using assms(1) unfolding path_root_def by simp
  then have \<open>hits_honest_node c hs j h sib n \<or> leaf_in c j h = leaf_in c j (hs j)\<close> by (rule walk_down_target)
  then show ?thesis using assms(3) leaf_inj by blast
qed

subsection \<open>Acceptance\<close>

text \<open>The program accepts a reveal for an attempt with context c, cell root r of depth n, and target set C when:
  the revealed secret s hashes (under H0) to a head h, the path proves h at index j under r, and the commitment
  input for the revealed action a with secret s hashes (under H1) into C. These are the program's three checks.\<close>

definition accepts :: \<open>'c \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> 'd set \<Rightarrow> 's \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'd) \<Rightarrow> 'a \<Rightarrow> bool\<close> where
  \<open>accepts c r n C s j sib a \<longleftrightarrow> j < 2 ^ n \<and> path_root c j (H0 (head_in c s)) sib n = r \<and> H1 (commit_in c a s) \<in> C\<close>

text \<open>The attempt's honest data: its secret su, its index ju in the cell, the honest heads hs (the head at ju is
  H0 of su's head input), and the set Req of requested actions at the cut.\<close>

definition alt_preimage :: \<open>'c \<Rightarrow> 's \<Rightarrow> bool\<close> where
  \<open>alt_preimage c su \<longleftrightarrow> (\<exists>s. s \<noteq> su \<and> H0 (head_in c s) = H0 (head_in c su))\<close>

definition fresh_hit :: \<open>'c \<Rightarrow> 's \<Rightarrow> 'a set \<Rightarrow> 'd set \<Rightarrow> bool\<close> where
  \<open>fresh_hit c su Req C \<longleftrightarrow> (\<exists>a. a \<notin> Req \<and> H1 (commit_in c a su) \<in> C)\<close>

text \<open>Lemma c (dead credentials), as the program checks it: a reveal accepted at the attempt's own index carries
  the attempt's secret, an alternative preimage of its head, or an H2 collision.\<close>

theorem dead_credentials:
  assumes acc: \<open>accepts c (tree c hs n 0) n C s ju sib a\<close>
    and head: \<open>hs ju = H0 (head_in c su)\<close>
  shows \<open>s = su \<or> alt_preimage c su \<or> H2_collision\<close>
proof (cases \<open>H0 (head_in c s) = hs ju\<close>)
  case True
  then have \<open>H0 (head_in c s) = H0 (head_in c su)\<close> using head by simp
  then show ?thesis unfolding alt_preimage_def by blast
next
  case False
  with acc show ?thesis using merkle_binding unfolding accepts_def by blast
qed

text \<open>Lemma d and the case split: an accepted reveal that executes an unrequested action is one of the three
  events. The honest digests in C need no separate case: opening one with su to an unrequested action is itself a
  fresh point landing in C, which is how the paper's Lemma d reduces to Fact 1.\<close>

theorem unrequested_acceptance:
  assumes acc: \<open>accepts c (tree c hs n 0) n C s ju sib a\<close>
    and head: \<open>hs ju = H0 (head_in c su)\<close>
    and unreq: \<open>a \<notin> Req\<close>
  shows \<open>alt_preimage c su \<or> H2_collision \<or> fresh_hit c su Req C\<close>
proof -
  have \<open>s = su \<or> alt_preimage c su \<or> H2_collision\<close> using acc head by (rule dead_credentials)
  moreover have \<open>s = su \<Longrightarrow> fresh_hit c su Req C\<close>
    using acc unreq unfolding accepts_def fresh_hit_def by blast
  ultimately show ?thesis by blast
qed

text \<open>Every honest digest in C opens only to its own requested action under su, unless H1 maps a second commitment
  input onto it, which is again a fresh hit when that action is unrequested (Lemma d as stated in the paper).\<close>

theorem honest_digest_opens_to_request:
  assumes \<open>H1 (commit_in c a su) = H1 (commit_in c a0 su)\<close>
    and \<open>a0 \<in> Req\<close> and \<open>H1 (commit_in c a0 su) \<in> C\<close>
  shows \<open>a \<in> Req \<or> fresh_hit c su Req C\<close>
  using assms unfolding fresh_hit_def by auto

text \<open>The seal (docs/PROVIDER-MODEL.md, e2e S20). A wallet that opens a window fills every place
  in it with its own digests in one all-or-nothing transaction, so the target set holds only honest digests of
  requested actions. Then an accepted reveal of an unrequested action needs an H1 collision (or one of the two
  events of Lemma c), and this holds even when the adversary knows the attempt's secret: a secret leaked by a lying
  provider opens nothing.\<close>

definition H1_collision :: bool where
  \<open>H1_collision \<longleftrightarrow> (\<exists>x y. x \<noteq> y \<and> H1 x = H1 y)\<close>

theorem sealed_window:
  assumes acc: \<open>accepts c (tree c hs n 0) n C s ju sib a\<close>
    and head: \<open>hs ju = H0 (head_in c su)\<close>
    and unreq: \<open>a \<notin> Req\<close>
    and sealed: \<open>C \<subseteq> (\<lambda>a0. H1 (commit_in c a0 su)) ` Req\<close>
  shows \<open>alt_preimage c su \<or> H2_collision \<or> H1_collision\<close>
proof -
  have \<open>s = su \<or> alt_preimage c su \<or> H2_collision\<close> using acc head by (rule dead_credentials)
  moreover have \<open>H1_collision\<close> if \<open>s = su\<close>
  proof -
    have \<open>H1 (commit_in c a su) \<in> C\<close> using acc that unfolding accepts_def by simp
    then obtain a0 where a0: \<open>a0 \<in> Req\<close> \<open>H1 (commit_in c a su) = H1 (commit_in c a0 su)\<close> using sealed by blast
    have \<open>a \<noteq> a0\<close> using a0(1) unreq by blast
    then have \<open>commit_in c a su \<noteq> commit_in c a0 su\<close> using commit_inj by blast
    then show ?thesis using a0(2) unfolding H1_collision_def by blast
  qed
  ultimately show ?thesis by blast
qed

text \<open>The encoding is used only through injectivity; the collision found is between distinct inputs, so it is a
  real collision of H2 and not an artefact of the encoding.\<close>

end

text \<open>A sanity check that the locale is not vacuous: with identity-like encodings into a free datatype and any
  hash functions, the assumptions hold.\<close>

datatype ('c, 'a, 's, 'd) inp = Head 'c 's | Commit 'c 'a 's | Leaf 'c nat 'd | Node 'c nat nat 'd 'd

interpretation free: frccr_events H0 H1 H2 Head Commit Leaf Node
  for H0 H1 H2 :: \<open>('c, 'a, 's, 'd) inp \<Rightarrow> 'd\<close>
  by unfold_locales simp_all

end
