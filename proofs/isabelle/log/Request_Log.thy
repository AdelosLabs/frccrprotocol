theory Request_Log
  imports Main
begin

text \<open>The program's log of executed request identifiers (programs/frccr/src/lib.rs, \<open>recent\<close> and \<open>recent_pos\<close>):
  a ring of \<open>n\<close> slots (32 in the program), all zero at registration. Executing an action with identifier \<open>r \<noteq> 0\<close>
  writes \<open>r\<close> at the cursor and moves the cursor on by one, modulo \<open>n\<close>; identifier zero writes nothing. An action
  is refused when its non-zero identifier is in the ring.

  What is proved: a non-zero identifier that executes twice has at least \<open>n\<close> other non-zero executions strictly
  between the two. So a device that retries with the same identifier is refused unless \<open>n\<close> other requests have
  executed since; the Tamarin model (proofs/frccr.spthy) covers everything else about request identifiers with an
  unbounded log.\<close>

locale request_log =
  fixes n :: nat and z :: 'r
  assumes n_pos: \<open>0 < n\<close>
begin

text \<open>One write: the slot at the cursor, then the cursor.\<close>
definition put :: \<open>(nat \<Rightarrow> 'r) \<times> nat \<Rightarrow> 'r \<Rightarrow> (nat \<Rightarrow> 'r) \<times> nat\<close> where
  \<open>put s r = ((fst s)(snd s := r), Suc (snd s) mod n)\<close>

text \<open>The ring after a sequence of writes, from registration.\<close>
definition ring :: \<open>'r list \<Rightarrow> (nat \<Rightarrow> 'r) \<times> nat\<close> where
  \<open>ring ys = fold (\<lambda>r s. put s r) ys (\<lambda>_. z, 0)\<close>

definition in_ring :: \<open>(nat \<Rightarrow> 'r) \<times> nat \<Rightarrow> 'r \<Rightarrow> bool\<close> where
  \<open>in_ring s r \<longleftrightarrow> (\<exists>i<n. fst s i = r)\<close>

lemma ring_snoc: \<open>ring (ys @ [r]) = put (ring ys) r\<close>
  by (simp add: ring_def)

lemma cursor: \<open>snd (ring ys) = length ys mod n\<close>
  by (induction ys rule: rev_induct) (simp_all add: ring_def put_def mod_Suc_eq)

text \<open>A slot keeps the last identifier written to it: the write at step \<open>k\<close> is still there after \<open>m\<close> writes,
  as long as fewer than \<open>n\<close> writes came after it.\<close>
lemma slot_keeps:
  assumes \<open>k < length ys\<close> \<open>length ys \<le> k + n\<close>
  shows \<open>fst (ring ys) (k mod n) = ys ! k\<close>
  using assms
proof (induction ys rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc r ys)
  let ?m = \<open>length ys\<close>
  have cur: \<open>snd (ring ys) = ?m mod n\<close> by (rule cursor)
  show ?case
  proof (cases \<open>k = ?m\<close>)
    case True
    then show ?thesis by (simp add: ring_snoc put_def cur)
  next
    case False
    then have k: \<open>k < ?m\<close> \<open>?m \<le> k + n\<close> using snoc.prems by simp_all
    have ih: \<open>fst (ring ys) (k mod n) = ys ! k\<close> using snoc.IH k by blast
    have ne: \<open>?m mod n \<noteq> k mod n\<close>
    proof
      assume eq: \<open>?m mod n = k mod n\<close>
      have d: \<open>0 < ?m - k\<close> \<open>?m - k < n\<close> using k snoc.prems by simp_all
      have \<open>n dvd ?m - k\<close> using eq k by (simp add: mod_eq_dvd_iff_nat)
      then have \<open>n \<le> ?m - k\<close> using d by (simp add: dvd_imp_le)
      then show False using d by simp
    qed
    show ?thesis using ih ne k by (simp add: ring_snoc put_def cur nth_append)
  qed
qed

text \<open>\<open>ys\<close> lists the non-zero identifiers in the order they executed; executions with identifier zero write
  nothing, so they do not appear. A run is accepted when no non-zero identifier was in the ring at
  the moment it executed.\<close>
definition accepted :: \<open>'r list \<Rightarrow> bool\<close> where
  \<open>accepted ys \<longleftrightarrow> (\<forall>q<length ys. ys ! q \<noteq> z \<longrightarrow> \<not> in_ring (ring (take q ys)) (ys ! q))\<close>

theorem repeat_needs_n_between:
  assumes acc: \<open>accepted ys\<close> and pq: \<open>p < q\<close> \<open>q < length ys\<close>
    and same: \<open>ys ! p = ys ! q\<close> and nz: \<open>ys ! q \<noteq> z\<close>
  shows \<open>n < q - p\<close>
proof (rule ccontr)
  assume \<open>\<not> n < q - p\<close>
  then have le: \<open>q \<le> p + n\<close> by simp
  have \<open>fst (ring (take q ys)) (p mod n) = take q ys ! p\<close>
    using slot_keeps[of p \<open>take q ys\<close>] pq le by simp
  then have \<open>in_ring (ring (take q ys)) (ys ! q)\<close>
    using pq same n_pos by (auto simp: in_ring_def intro!: exI[of _ \<open>p mod n\<close>])
  then show False using acc pq nz by (auto simp: accepted_def)
qed

text \<open>The same in words: between two executions of one non-zero identifier there are at least \<open>n\<close> other non-zero
  executions.\<close>
corollary at_least_n_others_between:
  assumes \<open>accepted ys\<close> \<open>p < q\<close> \<open>q < length ys\<close> \<open>ys ! p = ys ! q\<close> \<open>ys ! q \<noteq> z\<close>
  shows \<open>n \<le> q - p - 1\<close>
  using repeat_needs_n_between[OF assms] by simp

end

text \<open>The program's instance.\<close>
interpretation program_log: request_log 32 \<open>0 :: nat\<close>
  by unfold_locales simp

end
