(* FR-CCR, the head step (alternative preimages of a credential head), machine-checked in EasyCrypt
   (classical random oracle model).

   Setting. There are P attempts. The adversary chooses every attempt's secret s_j (so this holds even after the
   secrets are revealed), and the heads h_j = H((j, s_j)) are computed and given to it. With at most q oracle
   queries it outputs an attempt j and a value s'. It wins if s' <> s_j and H((j, s')) = h_j, that is, it found a
   second credential that the ledger would accept for attempt j.

   Theorem (win_bound). Pr[win] <= (q + 1) * P * eps_d.

   This is the classical counterpart of the paper's E_alt term, P (Q_head + 1)^2 / 2^lambda. *)

require import AllCore List FMap Distr StdOrder StdBigop FelTactic.
import StdOrder.RealOrder.

type secret, digest.

type input = int * secret.

op ddig  : digest distr.
op eps_d : real.
op q     : int.
op P     : int.

axiom ddig_ll : is_lossless ddig.
axiom ddig_le : forall x, mu1 ddig x <= eps_d.
axiom q_ge0   : 0 <= q.
axiom P_ge0   : 0 <= P.

module type Oracle = {
  proc o(x : input) : digest
}.

module type Adv (O : Oracle) = {
  proc pick() : secret list {}
  proc find(hs : digest list) : int * secret {O.o}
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

module ROI : Oracle = {
  var bad : bool
  var cl  : digest list
  var cnt : int

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin RO.m) {
      RO.m.[x] <- r;
      if (r \in cl) { bad <- true; }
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
  var ss : secret list
  var hs : digest list
  var m0 : (input, digest) fmap
}.

module G0 (A : Adv) = {
  proc main() : bool = {
    var h, i, j, s', r;
    RO.init();
    Log(RO).init();
    V.ss <@ A(Log(RO)).pick();
    V.hs <- [];
    i <- 0;
    while (i < P) {
      h <@ RO.o((i, nth witness V.ss i));
      V.hs <- rcons V.hs h;
      i <- i + 1;
    }
    (j, s') <@ A(Log(RO)).find(V.hs);
    r <@ RO.o((j, s'));
    return 0 <= j < P /\ s' <> nth witness V.ss j /\ r = nth witness V.hs j;
  }
}.

(* G0 with ghost bookkeeping: bad is set when a fresh value lands on a head. *)
module G1 (A : Adv) = {
  proc main() : bool = {
    var h, i, j, s', r;
    RO.init();
    Log(RO).init();
    V.ss <@ A(Log(RO)).pick();
    V.hs <- [];
    i <- 0;
    while (i < P) {
      h <@ RO.o((i, nth witness V.ss i));
      V.hs <- rcons V.hs h;
      i <- i + 1;
    }
    V.m0 <- RO.m;
    ROI.cl <- V.hs;
    ROI.bad <- false;
    ROI.cnt <- 0;
    (j, s') <@ A(Log(ROI)).find(V.hs);
    r <@ ROI.o((j, s'));
    return 0 <= j < P /\ s' <> nth witness V.ss j /\ r = nth witness V.hs j;
  }
}.

section.

declare module A <: Adv {-RO, -ROI, -Log, -V}.

lemma G0_G1 : equiv [G0(A).main ~ G1(A).main : ={glob A} ==> ={res}].
proof.
proc; inline RO.o ROI.o; wp; rnd; wp.
call (_: ={RO.m, Log.qs}).
+ by proc; inline *; sp; if => //; auto.
wp; while (={i, RO.m, V.ss, V.hs}); first by sim.
by wp; call (_: true); inline *; auto.
qed.

lemma G1_win : hoare [G1(A).main : true ==> res => ROI.bad].
proof.
proc; inline ROI.o.
wp; rnd; wp.
call (_: (forall (x : input), x \in V.m0 => RO.m.[x] = V.m0.[x]) /\
         (forall (x : input), x \in RO.m => x \notin V.m0 => oget RO.m.[x] \in ROI.cl => ROI.bad)).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
wp.
while (0 <= i <= P /\ size V.hs = i /\
       (forall (x : input), x \in RO.m => 0 <= x.`1 < i /\ x.`2 = nth witness V.ss x.`1)).
+ inline *; auto => />; smt(get_setE mem_set size_rcons).
wp; call (_: true); inline *; auto => />.
move=> ss; split; first smt(mem_empty P_ge0).
move=> m hs H1 _ H2 Hk _ [j s'] m1 b Hsub Hb r _ /=.
have HP : size hs = P by smt().
split.
+ move=> _ Hr Hj0 Hj1 Hs; rewrite get_set_sameE /= => Hrc.
  have : nth witness hs j \in hs by apply mem_nth; smt().
  smt().
move=> Hin Hj0 Hj1 Hs Hv.
have Hn : (j, s') \notin m.
+ by apply/negP => Hm; have := Hk _ Hm; smt().
apply (Hb _ Hin Hn); rewrite Hv; apply mem_nth; smt().
qed.

lemma G1_cnt : hoare [G1(A).main : true ==> ROI.cnt <= q + 1].
proof.
proc; inline ROI.o; wp; rnd; wp.
call (_: ROI.cnt <= size Log.qs /\ size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
wp; while (true); first by inline *; auto.
wp; call (_: true); inline *; auto => />; smt(q_ge0).
qed.

lemma G1_bad &m : Pr[G1(A).main() @ &m : ROI.bad] <= (q + 1)%r * (P%r * eps_d).
proof.
have -> : Pr[G1(A).main() @ &m : ROI.bad] = Pr[G1(A).main() @ &m : ROI.bad /\ ROI.cnt <= q + 1].
+ byequiv (_: ={glob A} ==> ={ROI.bad, ROI.cnt} /\ ROI.cnt{2} <= q + 1) => //.
  conseq (_: _ ==> ={ROI.bad, ROI.cnt}) _ G1_cnt => //.
  by sim.
fel 10 ROI.cnt (fun _ => P%r * eps_d) (q + 1) ROI.bad
    [Log(ROI).o : (size Log.qs < q); ROI.o : true] (size ROI.cl <= P) => //.
+ by rewrite Bigreal.sumri_const; smt(q_ge0).
+ inline *; wp.
  while (size V.hs = i /\ i <= P); first by auto => />; smt(size_rcons).
  wp; call (_: true); auto => />; smt(P_ge0).
+ proc; wp; rnd (fun r => r \in ROI.cl). skip => /> &hr Hc0 Hc1 Hnb Hcl.
  + apply (ler_trans ((size ROI.cl{hr})%r * eps_d)).
    + by apply mu_mem_le_mu1 => x; apply ddig_le.
    smt(ddig_le ge0_mu).
  + move=> _; smt(ddig_le ge0_mu P_ge0).
move=> c; proc; auto => /> /#.
qed.

lemma win_bound &m : Pr[G0(A).main() @ &m : res] <= (q + 1)%r * P%r * eps_d.
proof.
have -> : Pr[G0(A).main() @ &m : res] = Pr[G1(A).main() @ &m : res] by byequiv G0_G1.
have : Pr[G1(A).main() @ &m : res] <= Pr[G1(A).main() @ &m : ROI.bad].
+ byequiv (_: ={glob A} ==> ={res, ROI.bad} /\ (res{2} => ROI.bad{2})) => //.
  + by conseq (_: _ ==> ={res, ROI.bad}) _ G1_win => //; sim.
move=> h; have := G1_bad &m; smt().
qed.

end section.
