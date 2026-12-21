(* FR-CCR, the commitment hop for many targets at once, machine-checked in EasyCrypt (classical random oracle model).

   Setting. There are P targets (accounts and attempts). The adversary chooses the owner's action for each target.
   Target j has its own secret s_j, and its commitment is c_j = H(s_j, (j, a_j)): the target's index is part of the
   hashed input, as FR-CCR binds the account and attempt into every commitment. With at most q oracle queries the
   adversary picks a target j and places a commitment c1 for an action a1. It wins if a1 <> a_j and the commitment
   opens under target j's secret: H(s_j, (j, a1)) = c1.

   Theorem (win_bound). Pr[win] <= q * P * eps_s + eps_d.

   Proof as in Commit.ec: G0 is real; G1 answers the owners' commitments and the final evaluation with fresh
   samples, equal to G0 unless the adversary queried H at a point whose secret is one of the targets'; G2 draws the
   secrets after the adversary, and the union bound over P targets and q queries gives q * P * eps_s.

   Scope: one forgery attempt per run and a classical adversary. A run that places K forgery attempts is covered by
   the union bound K times eps_d on the last term. The quantum version is the paper's Theorem 1. *)

require import AllCore List FMap Distr DList StdOrder.
import StdOrder.RealOrder.

type secret, action, digest.

type input = secret * (int * action).

op dsecret : secret distr.
op ddig    : digest distr.
op eps_s   : real.
op eps_d   : real.
op q       : int.
op P       : int.

axiom dsecret_ll : is_lossless dsecret.
axiom ddig_ll    : is_lossless ddig.
axiom dsecret_le : forall x, mu1 dsecret x <= eps_s.
axiom ddig_le    : forall x, mu1 ddig x <= eps_d.
axiom q_ge0      : 0 <= q.
axiom P_ge0      : 0 <= P.

(* n independent draws: the chance that one of them satisfies p is at most n times the chance for one draw. *)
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
  proc choose(cs : digest list) : int * action * digest {O.o}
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

module G0 (A : Adv) = {
  var ss : secret list
  var acts : action list

  proc main() : bool = {
    var cs, c, i, j, a1, c1, r;
    RO.init();
    Log(RO).init();
    acts <@ A(Log(RO)).pick();
    ss <$ dlist dsecret P;
    cs <- [];
    i <- 0;
    while (i < P) {
      c <@ RO.o(nth witness ss i, (i, nth witness acts i));
      cs <- rcons cs c;
      i <- i + 1;
    }
    (j, a1, c1) <@ A(Log(RO)).choose(cs);
    r <@ RO.o(nth witness ss j, (j, a1));
    return 0 <= j < P /\ a1 <> nth witness acts j /\ r = c1;
  }
}.

module G1 (A : Adv) = {
  var ss : secret list
  var acts : action list

  proc main() : bool = {
    var cs, c, i, j, a1, c1, r;
    RO.init();
    Log(RO).init();
    acts <@ A(Log(RO)).pick();
    ss <$ dlist dsecret P;
    cs <- [];
    i <- 0;
    while (i < P) {
      c <$ ddig;
      cs <- rcons cs c;
      i <- i + 1;
    }
    (j, a1, c1) <@ A(Log(RO)).choose(cs);
    r <$ ddig;
    return 0 <= j < P /\ a1 <> nth witness acts j /\ r = c1;
  }
}.

module G2 (A : Adv) = {
  var ss : secret list
  var acts : action list

  proc main() : bool = {
    var cs, c, i, j, a1, c1, r;
    RO.init();
    Log(RO).init();
    acts <@ A(Log(RO)).pick();
    cs <- [];
    i <- 0;
    while (i < P) {
      c <$ ddig;
      cs <- rcons cs c;
      i <- i + 1;
    }
    (j, a1, c1) <@ A(Log(RO)).choose(cs);
    r <$ ddig;
    ss <$ dlist dsecret P;
    return 0 <= j < P /\ a1 <> nth witness acts j /\ r = c1;
  }
}.

op badm (ss : secret list) (qs : input list) = has (fun (x : input) => x.`1 \in ss) qs.

section.

declare module A <: Adv {-RO, -Log, -G0, -G1, -G2}.

declare axiom A_pick_ll : forall (O <: Oracle {-A}), islossless A(O).pick.
declare axiom A_choose_ll : forall (O <: Oracle {-A}), islossless O.o => islossless A(O).choose.

lemma Log_o_ll : islossless Log(RO).o.
proof. proc; sp; if => //; inline *; auto => />; smt(ddig_ll). qed.

lemma G0_G1 :
  equiv [G0(A).main ~ G1(A).main :
         ={glob A} ==> !badm G1.ss{2} Log.qs{2} => ={res}].
proof.
proc; inline *.
wp; rnd; wp.
call (_: badm G1.ss Log.qs,
         ={Log.qs} /\ G0.ss{1} = G1.ss{2} /\ G0.acts{1} = G1.acts{2} /\
         (forall (x : input), !(x.`1 \in G1.ss{2}) => RO.m{1}.[x] = RO.m{2}.[x]) /\
         (forall (x : input), x \in RO.m{1} => x.`1 \in G0.ss{1} =>
            exists k, 0 <= k < P /\ x = (nth witness G0.ss{1} k, (k, nth witness G0.acts{1} k)))).
+ exact A_choose_ll.
+ proc; inline *; sp; if => //.
  auto => /> &1 &2; rewrite /badm /=.
  smt(get_setE mem_set).
+ by move=> &2 _; exact Log_o_ll.
+ move=> &1; proc; inline *; sp; if; auto => />; smt(ddig_ll).
while (={i, cs} /\ 0 <= i{1} /\ i{1} <= P /\ G0.ss{1} = G1.ss{2} /\ G0.acts{1} = G1.acts{2} /\
       size G0.ss{1} = P /\ RO.m{2} = empty /\
       (forall (x : input), x \in RO.m{1} =>
          exists k, 0 <= k < i{1} /\ x = (nth witness G0.ss{1} k, (k, nth witness G0.acts{1} k)))).
+ auto => />; smt(get_setE mem_set).
wp; rnd; call (_: true); auto => />.
move=> acts ss Hss; have Hsz : size ss = P by exact (supp_dlist_size _ _ _ P_ge0 Hss).
split; first by split; [smt(P_ge0) | smt(mem_empty)].
move=> m i Hi _ Hi0 HiP _ Hkeys.
have Hown : forall (x : input), x \in m => x.`1 \in ss /\
    exists k, 0 <= k < P /\ x = (nth witness ss k, (k, nth witness acts k)).
+ move=> x /Hkeys [k [Hk ->]] /=; split; [apply mem_nth | exists k]; smt().
split.
+ move=> _; split; [smt(emptyE) | smt()].
move=> _ _ rL rR AL qsL mL AR qsR mR Hinv r1 _.
split => Hm Hnb; have [#] Hr _ _ _ Hk2 := Hinv Hnb; rewrite -Hr.
+ by rewrite get_set_sameE.
case: (0 <= rL.`1 < P) => Hj //=.
case: (rL.`2 = nth witness acts rL.`1) => Ha //=.
have [k [Hk Heq]] := Hk2 _ Hm _; first by rewrite /= mem_nth /#.
smt().
qed.


lemma G1_G2 :
  equiv [G1(A).main ~ G2(A).main :
         ={glob A} ==> ={res} /\ badm G1.ss{1} Log.qs{1} = badm G2.ss{2} Log.qs{2}].
proof.
proc.
swap{1} 4 5.
rnd; rnd.
call (_: ={RO.m, Log.qs}); first by sim.
while (={i, cs}); first by auto.
wp; call (_: true).
by inline *; auto.
qed.

lemma G1_res &m : Pr[G1(A).main() @ &m : res] <= eps_d.
proof.
byphoare => //.
proc.
seq 8 : true 1%r eps_d 0%r 0%r => //.
rnd. skip => /> &hr.
+ apply (ler_trans (mu1 ddig c1{hr})); last exact ddig_le.
  by apply mu_le => /#.
move=> _; smt(ddig_le ge0_mu).
qed.

lemma G2_bad &m : Pr[G2(A).main() @ &m : badm G2.ss Log.qs] <= q%r * (P%r * eps_s).
proof.
byphoare => //.
proc.
seq 8 : (size Log.qs <= q) 1%r (q%r * (P%r * eps_s)) 0%r 0%r => //.
+ rnd. skip => /> &hr Hsz; rewrite /badm.
  apply (ler_trans ((size Log.qs{hr})%r * (P%r * eps_s))).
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
rnd; call (_: size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
while (size Log.qs <= q); first by auto.
wp; call (_: size Log.qs <= q); inline *; auto => />; smt(q_ge0).
qed.

lemma win_bound &m :
  Pr[G0(A).main() @ &m : res] <= q%r * P%r * eps_s + eps_d.
proof.
have h01 : Pr[G0(A).main() @ &m : res] <= Pr[G1(A).main() @ &m : res \/ badm G1.ss Log.qs].
+ by byequiv G0_G1 => /#.
have h12 : Pr[G1(A).main() @ &m : badm G1.ss Log.qs] = Pr[G2(A).main() @ &m : badm G2.ss Log.qs].
+ by byequiv G1_G2 => /#.
have hor : Pr[G1(A).main() @ &m : res \/ badm G1.ss Log.qs]
        <= Pr[G1(A).main() @ &m : res] + Pr[G1(A).main() @ &m : badm G1.ss Log.qs].
+ by rewrite Pr[mu_or]; smt(mu_bounded).
smt(G1_res G2_bad).
qed.

end section.
