(* FR-CCR, the commitment hop with a two-phase adversary, machine-checked in EasyCrypt (classical random oracle).

   Setting. There are P targets. The adversary chooses the owner's action a_j for every target; target j has its own
   secret s_j and the owner's commitment is c_j = H(s_j, (j, a_j)).
   Phase 1 (before the close): with oracle access, the adversary sees the P commitments and places up to K
   commitments of its own, each a pair (target j, digest c).
   Phase 2 (after the close): every secret is revealed; with further oracle access the adversary picks one of its
   commitments and an action a1. It wins if a1 <> a_j and H(s_j, (j, a1)) = c.
   The adversary makes at most q oracle queries over both phases.

   Theorem (win_bound). Pr[win] <= q * P * eps_s + (q + 1) * K * eps_d.

   The first term is phase 1 touching a secret; the second is a fresh hash value, among the q phase-2 queries and
   the ledger's final check, landing on one of the K committed digests. This supersedes Commit.ec and Multi.ec,
   whose adversary had to name its action when it committed. *)

require import AllCore List FMap Distr DList StdOrder StdBigop FelTactic.
import StdOrder.RealOrder.

type secret, action, digest.

type input = secret * (int * action).

op dsecret : secret distr.
op ddig    : digest distr.
op eps_s   : real.
op eps_d   : real.
op q       : int.
op P       : int.
op K       : int.

axiom dsecret_ll : is_lossless dsecret.
axiom ddig_ll    : is_lossless ddig.
axiom dsecret_le : forall x, mu1 dsecret x <= eps_s.
axiom ddig_le    : forall x, mu1 ddig x <= eps_d.
axiom q_ge0      : 0 <= q.
axiom P_ge0      : 0 <= P.
axiom K_ge0      : 0 <= K.

op own (ss : secret list) (acts : action list) (i : int) : input =
  (nth witness ss i, (i, nth witness acts i)).

op isown (ss : secret list) (acts : action list) (x : input) =
  0 <= x.`2.`1 < P /\ x = own ss acts x.`2.`1.

op badm (ss : secret list) (qs : input list) = has (fun (x : input) => x.`1 \in ss) qs.

op win (ss : secret list) (acts : action list) (coms : (int * digest) list) (k : int) (a1 : action) (r : digest) =
  0 <= k < size coms /\ 0 <= (nth witness coms k).`1 < P /\
  a1 <> nth witness acts (nth witness coms k).`1 /\ r = (nth witness coms k).`2.

lemma mu_dlist_has ['a] (d : 'a distr) (p : 'a -> bool) n :
  0 <= n => mu (dlist d n) (has p) <= n%r * mu d p.
proof.
elim n => [|n ge0 ih].
+ by rewrite dlist0 // dunitE.
rewrite dlistS // dmapE /(\o) /=.
rewrite (mu_eq _ _ (predU (fun (xy : 'a * 'a list) => p xy.`1) (fun (xy : 'a * 'a list) => has p xy.`2))).
+ by move=> [x xs].
rewrite mu_or.
have e1 := dprodEl d (dlist d n) p.
have e2 := dprodEr d (dlist d n) (has p).
have b1 : weight (dlist d n) <= 1%r by smt(mu_bounded).
have b2 : weight d <= 1%r by smt(mu_bounded).
have g1 : 0%r <= mu d p by smt(ge0_mu).
have g2 : 0%r <= mu (dlist d n) (has p) by smt(ge0_mu).
have g3 : 0%r <= mu (d `*` dlist d n) (predI (fun (xy : 'a * 'a list) => p xy.`1) (fun (xy : 'a * 'a list) => has p xy.`2)) by smt(ge0_mu).
have m1 : mu d p * weight (dlist d n) <= mu d p by smt().
have m2 : mu (dlist d n) (has p) * weight d <= mu (dlist d n) (has p) by smt().
smt().
qed.

module type Oracle = {
  proc o(x : input) : digest
}.

module type Adv (O : Oracle) = {
  proc pick() : action list {}
  proc commit(cs : digest list) : (int * digest) list {O.o}
  proc open(ss : secret list) : int * action {O.o}
}.

module RO : Oracle = {
  var m : (input, digest) fmap

  proc init() : unit = { m <- empty; }

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin m) { m.[x] <- r; }
    return oget m.[x];
  }
}.

(* The same oracle with ghost bookkeeping for phase 2: bad2 is set when a fresh value lands on a committed digest. *)
module ROI : Oracle = {
  var bad2 : bool
  var cl   : digest list
  var cnt  : int

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin RO.m) {
      RO.m.[x] <- r;
      if (r \in cl) { bad2 <- true; }
    }
    cnt <- cnt + 1;
    return oget RO.m.[x];
  }
}.

module Log (O : Oracle) : Oracle = {
  var qs : input list

  proc init() : unit = { qs <- []; }

  proc o(x : input) : digest = {
    var r;
    r <- witness;
    if (size qs < q) {
      qs <- x :: qs;
      r <@ O.o(x);
    }
    return r;
  }
}.

module V = {
  var ss   : secret list
  var acts : action list
  var cs   : digest list
  var qs1  : input list
  var m0   : (input, digest) fmap
}.

module G0 (A : Adv) = {
  proc main() : bool = {
    var c, i, coms, k, a1, r;
    RO.init();
    Log(RO).init();
    V.acts <@ A(Log(RO)).pick();
    V.ss <$ dlist dsecret P;
    V.cs <- [];
    i <- 0;
    while (i < P) {
      c <@ RO.o(own V.ss V.acts i);
      V.cs <- rcons V.cs c;
      i <- i + 1;
    }
    coms <@ A(Log(RO)).commit(V.cs);
    coms <- take K coms;
    V.qs1 <- Log.qs;
    (k, a1) <@ A(Log(RO)).open(V.ss);
    r <@ RO.o(nth witness V.ss (nth witness coms k).`1, ((nth witness coms k).`1, a1));
    return win V.ss V.acts coms k a1 r;
  }
}.

module G1 (A : Adv) = {
  proc main() : bool = {
    var c, i, coms, k, a1, r;
    RO.init();
    Log(RO).init();
    V.acts <@ A(Log(RO)).pick();
    V.ss <$ dlist dsecret P;
    V.cs <- [];
    i <- 0;
    while (i < P) {
      c <$ ddig;
      V.cs <- rcons V.cs c;
      i <- i + 1;
    }
    coms <@ A(Log(RO)).commit(V.cs);
    coms <- take K coms;
    V.qs1 <- Log.qs;
    i <- 0;
    while (i < P) {
      RO.m.[own V.ss V.acts i] <- nth witness V.cs i;
      i <- i + 1;
    }
    V.m0 <- RO.m;
    ROI.cl <- map snd coms;
    ROI.bad2 <- false;
    ROI.cnt <- 0;
    (k, a1) <@ A(Log(ROI)).open(V.ss);
    r <@ ROI.o(nth witness V.ss (nth witness coms k).`1, ((nth witness coms k).`1, a1));
    return win V.ss V.acts coms k a1 r;
  }
}.

module G1b (A : Adv) = {
  proc main() : bool = {
    var c, i, coms, k, a1, r;
    RO.init();
    Log(RO).init();
    V.acts <@ A(Log(RO)).pick();
    V.cs <- [];
    i <- 0;
    while (i < P) {
      c <$ ddig;
      V.cs <- rcons V.cs c;
      i <- i + 1;
    }
    coms <@ A(Log(RO)).commit(V.cs);
    coms <- take K coms;
    V.qs1 <- Log.qs;
    V.ss <$ dlist dsecret P;
    i <- 0;
    while (i < P) {
      RO.m.[own V.ss V.acts i] <- nth witness V.cs i;
      i <- i + 1;
    }
    V.m0 <- RO.m;
    ROI.cl <- map snd coms;
    ROI.bad2 <- false;
    ROI.cnt <- 0;
    (k, a1) <@ A(Log(ROI)).open(V.ss);
    r <@ ROI.o(nth witness V.ss (nth witness coms k).`1, ((nth witness coms k).`1, a1));
    return win V.ss V.acts coms k a1 r;
  }
}.

section.

declare module A <: Adv {-RO, -ROI, -Log, -V}.

declare axiom A_pick_ll : forall (O <: Oracle {-A}), islossless A(O).pick.
declare axiom A_commit_ll : forall (O <: Oracle {-A}), islossless O.o => islossless A(O).commit.
declare axiom A_open_ll : forall (O <: Oracle {-A}), islossless O.o => islossless A(O).open.

lemma Log_RO_ll : islossless Log(RO).o.
proof. proc; sp; if => //; inline *; auto => />; smt(ddig_ll). qed.

lemma Log_ROI_ll : islossless Log(ROI).o.
proof. proc; sp; if => //; inline *; auto => />; smt(ddig_ll). qed.

lemma G0_G1 :
  equiv [G0(A).main ~ G1(A).main :
         ={glob A} ==> !badm V.ss{2} V.qs1{2} => ={res}].
proof.
proc; inline *.
wp; rnd; wp.
call (_: badm V.ss V.qs1, ={RO.m, Log.qs, V.ss, V.acts, V.qs1}).
+ exact A_open_ll.
+ by proc; inline *; sp; if => //; auto.
+ by move=> &2 _; exact Log_RO_ll.
+ by move=> &1; proc; sp; if; inline *; auto => />; smt(ddig_ll).
wp.
while{2} (0 <= i{2} <= P /\ size V.ss{2} = P /\ size V.cs{2} = P /\
          (!badm V.ss{2} V.qs1{2} =>
             ={glob A, Log.qs, V.ss, V.acts, V.cs} /\ V.qs1{2} = Log.qs{1} /\ coms{2} = take K coms{1} /\
             (forall (x : input), RO.m{2}.[x] =
                if isown V.ss{2} V.acts{2} x /\ x.`2.`1 < i{2} then Some (nth witness V.cs{2} x.`2.`1)
                else if x.`1 \in V.ss{2} then None else RO.m{1}.[x]) /\
             (forall (x : input), isown V.ss{1} V.acts{1} x => RO.m{1}.[x] = Some (nth witness V.cs{1} x.`2.`1)) /\
             (forall (x : input), !isown V.ss{1} V.acts{1} x => x.`1 \in V.ss{1} => RO.m{1}.[x] = None)))
         (P - i{2}).
+ move=> &1 z; auto => /> &2 *; smt(get_setE).
wp.
call (_: badm V.ss Log.qs,
         ={Log.qs, V.ss, V.acts, V.cs} /\ size V.ss{1} = P /\ size V.cs{1} = P /\
         (forall (x : input), !(x.`1 \in V.ss{1}) => RO.m{1}.[x] = RO.m{2}.[x]) /\
         (forall (x : input), isown V.ss{1} V.acts{1} x => RO.m{1}.[x] = Some (nth witness V.cs{1} x.`2.`1)) /\
         (forall (x : input), !isown V.ss{1} V.acts{1} x => x.`1 \in V.ss{1} => RO.m{1}.[x] = None) /\
         (forall (x : input), x \in RO.m{2} => !(x.`1 \in V.ss{2}))).
+ exact A_commit_ll.
+ proc; inline *; sp; if => //.
  auto => /> &1 &2; rewrite /badm /=.
  smt(get_setE mem_set mem_nth).
+ by move=> &2 _; exact Log_RO_ll.
+ by move=> &1; proc; sp; if; inline *; auto => />; smt(ddig_ll).
while (={i, V.cs, V.ss, V.acts, Log.qs, glob A} /\ 0 <= i{1} <= P /\ size V.cs{1} = i{1} /\
       size V.ss{1} = P /\ RO.m{2} = empty /\ Log.qs{1} = [] /\
       (forall (x : input), RO.m{1}.[x] =
          if isown V.ss{1} V.acts{1} x /\ x.`2.`1 < i{1} then Some (nth witness V.cs{1} x.`2.`1) else None)).
+ auto => /> &1 &2 *; smt(get_setE mem_set nth_rcons size_rcons).
wp; rnd; call (_: true); auto => />.
move=> acts ss Hss; have Hsz := supp_dlist_size _ _ _ P_ge0 Hss.
split; first smt(emptyE P_ge0).
move=> m cs H1 _ H2 H3 _ Hm.
have HcsP : size cs = P by smt().
have Hmem : forall (x : input), isown ss acts x => x.`1 \in ss by smt(mem_nth).
split.
+ move=> _; split; first done.
  split; first by move=> x Hx; rewrite Hm emptyE /#.
  split; first by move=> x H0 HP Hx; rewrite Hm /isown /#.
  split; first by move=> x Hx _; rewrite Hm /#.
  by move=> x; rewrite mem_empty.
move=> _ Hdisj Hown Hnot _ rL rR AL qsL mL AR qsR mR Hinv.
split; first by smt(P_ge0).
move=> mR0 i0; split; first smt().
move=> Hi Hi0 HiP HJ.
split.
+ move=> Hnb; have [#] HA Hq _ Hc HJ1 HJ2 HJ3 := HJ Hnb.
  do! split => //.
  apply fmap_eqP => x; rewrite HJ1.
  have -> /= : i0 = P by smt().
  smt().
move=> _ rl rr AL1 qs0 m1 AR1 qsR1 mR1 Hinv2 r1 _.
case: (badm ss qsR) => [/# | Hnb].
have [#] Hr _ Hm1 _ _ := Hinv2 Hnb.
have [#] _ _ _ Hc _ _ _ := HJ Hnb.
by rewrite Hr Hm1 Hc.
qed.


lemma G1_G1b :
  equiv [G1(A).main ~ G1b(A).main :
         ={glob A} ==> ={res, V.ss, V.qs1, ROI.bad2, ROI.cnt}].
proof. proc; swap{1} 4 6; sim. qed.

lemma G1b_bad1 &m : Pr[G1b(A).main() @ &m : badm V.ss V.qs1] <= q%r * (P%r * eps_s).
proof.
byphoare => //.
proc.
seq 9 : (size V.qs1 <= q) 1%r (q%r * (P%r * eps_s)) 0%r 0%r => //.
+ seq 1 : (badm V.ss V.qs1) (q%r * (P%r * eps_s)) 1%r 1%r 0%r (size V.qs1 <= q) => //.
  + by auto.
  + rnd. skip => /> &hr Hsz; rewrite /badm.
    apply (ler_trans ((size V.qs1{hr})%r * (P%r * eps_s))).
    + apply (mu_has_leM (fun (zs : secret list) (x : input) => x.`1 \in zs)) => x _ /=.
      apply (ler_trans (P%r * mu1 dsecret x.`1)).
      + have := mu_dlist_has dsecret (pred1 x.`1) P P_ge0.
        have -> : has (pred1 x.`1) = fun (ss : secret list) => x.`1 \in ss.
        + by apply fun_ext => ss; rewrite has_pred1.
        by [].
      smt(dsecret_le P_ge0).
    smt(dsecret_le ge0_mu P_ge0).
  + move=> _; smt(dsecret_le ge0_mu q_ge0 P_ge0).
  hoare.
  inline *; wp; rnd; wp.
  call (_: true); auto.
  while (true); first by auto.
  by auto.
hoare.
wp; call (_: size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
while (true); first by auto.
wp; call (_: true); inline *; auto => />; smt(q_ge0).
qed.

lemma G1_win :
  hoare [G1(A).main : true ==> res => badm V.ss V.qs1 \/ ROI.bad2].
proof.
proc; inline ROI.o.
wp; rnd; wp.
call (_: (forall (x : input), x \in V.m0 => RO.m.[x] = V.m0.[x]) /\
         (forall (x : input), x \in RO.m => x \notin V.m0 => oget RO.m.[x] \in ROI.cl => ROI.bad2)).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
wp.
while (0 <= i <= P /\ size V.ss = P /\
       (forall (x : input), x \in RO.m => x \in V.qs1 \/ (isown V.ss V.acts x /\ x.`2.`1 < i))).
+ auto => />; smt(get_setE mem_set).
wp.
call (_: forall (x : input), x \in RO.m => x \in Log.qs).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
while (true); first by auto.
wp; rnd; call (_: true); inline *; auto => />.
move=> acts ss Hss i _; have Hsz := supp_dlist_size _ _ _ P_ge0 Hss.
split; first smt(mem_empty).
move=> _ coms qs m Hq; split; first smt(P_ge0).
move=> m0 i0 Hi0 _ _ _ Hk0 _ [k a1] m1 bad2 Hsub Hb r _ /=.
pose cms := take K coms.
pose j := (nth witness cms k).`1.
pose c := (nth witness cms k).`2.
have Hcl : 0 <= k < size cms => c \in unzip2 cms.
+ by move=> Hk; rewrite /c /unzip2; apply (map_f snd); apply mem_nth.
have Hbad : 0 <= j < P => a1 <> nth witness acts j => (nth witness ss j, (j, a1)) \in m0 => badm ss qs.
+ move=> Hj Ha Hin; have [Hq0 | [Hown _]] := Hk0 _ Hin.
  + rewrite /badm hasP; exists (nth witness ss j, (j, a1)) => /=.
    by split => //; apply mem_nth; smt().
  by move: Hown; rewrite /isown /own /= => [#] _ _ /#.
split.
+ move=> _ Hr Hk1 Hk2 Hj1 Hj2 _; rewrite get_set_sameE /= => Hrc.
  by have := Hcl _; [smt() | smt()].
move=> Hin Hk1 Hk2 Hj1 Hj2 Ha Hv.
case: ((nth witness ss j, (j, a1)) \in m0) => Hm0.
+ by left; apply Hbad.
by right; apply (Hb _ Hin Hm0); rewrite Hv; apply Hcl.
qed.


lemma G1_cnt : hoare [G1(A).main : true ==> ROI.cnt <= q + 1].
proof.
proc; inline ROI.o; wp; rnd; wp.
call (_: ROI.cnt + size V.qs1 <= size Log.qs /\ size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
wp; while (true); first by auto.
wp; call (_: size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
while (true); first by auto.
wp; rnd; call (_: true); inline *; auto => />; smt(q_ge0 size_ge0).
qed.

lemma G1_bad2 &m : Pr[G1(A).main() @ &m : ROI.bad2] <= (q + 1)%r * (K%r * eps_d).
proof.
have -> : Pr[G1(A).main() @ &m : ROI.bad2] = Pr[G1(A).main() @ &m : ROI.bad2 /\ ROI.cnt <= q + 1].
+ byequiv (_: ={glob A} ==> ={ROI.bad2, ROI.cnt} /\ ROI.cnt{2} <= q + 1) => //.
  conseq (_: _ ==> ={ROI.bad2, ROI.cnt}) _ G1_cnt => //.
  by sim.
fel 16 ROI.cnt (fun _ => K%r * eps_d) (q + 1) ROI.bad2
    [Log(ROI).o : (size Log.qs < q); ROI.o : true] (size ROI.cl <= K) => //.
+ by rewrite Bigreal.sumri_const; smt(q_ge0).
+ inline *; wp.
  while (true); first by auto.
  wp; call (_: true); first by proc; inline *; auto.
  while (true); first by auto.
  wp; rnd; call (_: true); auto => />; smt(size_map size_take K_ge0).
+ proc; wp; rnd (fun r => r \in ROI.cl). skip => /> &hr Hc0 Hc1 Hnb Hcl.
  + apply (ler_trans ((size ROI.cl{hr})%r * eps_d)).
    + by apply mu_mem_le_mu1 => x; apply ddig_le.
    smt(ddig_le ge0_mu).
  + move=> _; smt(ddig_le ge0_mu K_ge0).
move=> c; proc; auto => /> /#.
qed.


lemma win_bound &m :
  Pr[G0(A).main() @ &m : res] <= q%r * P%r * eps_s + (q + 1)%r * K%r * eps_d.
proof.
have h01 : Pr[G0(A).main() @ &m : res] <= Pr[G1(A).main() @ &m : res \/ badm V.ss V.qs1].
+ by byequiv G0_G1 => /#.
have h1 : Pr[G1(A).main() @ &m : res \/ badm V.ss V.qs1]
       <= Pr[G1(A).main() @ &m : badm V.ss V.qs1 \/ ROI.bad2].
+ byequiv (_: ={glob A} ==> ={res, V.ss, V.qs1, ROI.bad2} /\ (res{2} => badm V.ss{2} V.qs1{2} \/ ROI.bad2{2})) => //.
  + by conseq (_: _ ==> ={res, V.ss, V.qs1, ROI.bad2}) _ G1_win => //; sim.
  smt().
have hor : Pr[G1(A).main() @ &m : badm V.ss V.qs1 \/ ROI.bad2]
        <= Pr[G1(A).main() @ &m : badm V.ss V.qs1] + Pr[G1(A).main() @ &m : ROI.bad2].
+ by rewrite Pr[mu_or]; smt(mu_bounded).
have h1b : Pr[G1(A).main() @ &m : badm V.ss V.qs1] = Pr[G1b(A).main() @ &m : badm V.ss V.qs1].
+ by byequiv G1_G1b.
smt(G1b_bad1 G1_bad2).
qed.

end section.
