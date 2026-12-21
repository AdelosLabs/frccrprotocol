(* FR-CCR, the commitment hop, machine-checked in EasyCrypt (classical random oracle model).

   Setting. The owner picks an action a0 (the adversary chooses it), draws the attempt's secret s, and publishes the
   commitment c0 = H(s, a0). Before the close, the adversary, with at most q queries to H, places a commitment c1 for
   an action a1. After the close the secret is revealed, and the adversary wins if c1 opens to a1 <> a0, that is
   H(s, a1) = c1.

   Theorem (win_bound). Pr[win] <= q * eps_s + eps_d, where eps_s bounds the probability of any one secret
   (2^-kappa) and eps_d the probability of any one digest (2^-lambda).

   Proof by three games. G0 is the real game. G1 answers c0 and the final H(s, a1) with fresh samples; G0 and G1
   agree unless the adversary queried H at some point (s, _) (the bad event). In G2 the secret is drawn after the
   adversary has finished, and the bad event is a fresh secret landing in a list of at most q queried secrets.

   Scope: one attempt, one honest commitment, classical adversary. The paper's Theorem 1 covers many targets and
   quantum adversaries with the compressed-oracle lemmas of Lie and Marsh; those are not mechanised here. *)

require import AllCore List FMap Distr.

type secret, action, digest.

op dsecret : secret distr.
op ddig    : digest distr.
op eps_s   : real.
op eps_d   : real.
op q       : int.

axiom dsecret_ll : is_lossless dsecret.
axiom ddig_ll    : is_lossless ddig.
axiom dsecret_le : forall x, mu1 dsecret x <= eps_s.
axiom ddig_le    : forall x, mu1 ddig x <= eps_d.
axiom q_ge0      : 0 <= q.

module type Oracle = {
  proc o(x : secret * action) : digest
}.

module type Adv (O : Oracle) = {
  proc pick() : action {}
  proc choose(c0 : digest) : action * digest {O.o}
}.

(* A lazily sampled random oracle. *)
module RO : Oracle = {
  var m : (secret * action, digest) fmap

  proc init() : unit = { m <- empty; }

  proc o(x : secret * action) : digest = {
    var r;
    r <$ ddig;
    if (x \notin m) { m.[x] <- r; }
    return oget m.[x];
  }
}.

(* The adversary's interface: at most q queries, each one logged. *)
module Log (O : Oracle) : Oracle = {
  var qs : (secret * action) list

  proc init() : unit = { qs <- []; }

  proc o(x : secret * action) : digest = {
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
  var s : secret
  var a : action

  proc main() : bool = {
    var a0, a1, c0, c1, r;
    RO.init();
    Log(RO).init();
    a0 <@ A(Log(RO)).pick();
    a <- a0;
    s <$ dsecret;
    c0 <@ RO.o(s, a0);
    (a1, c1) <@ A(Log(RO)).choose(c0);
    r <@ RO.o(s, a1);
    return a1 <> a0 /\ r = c1;
  }
}.

module G1 (A : Adv) = {
  var s : secret

  proc main() : bool = {
    var a0, a1, c0, c1, r;
    RO.init();
    Log(RO).init();
    a0 <@ A(Log(RO)).pick();
    s <$ dsecret;
    c0 <$ ddig;
    (a1, c1) <@ A(Log(RO)).choose(c0);
    r <$ ddig;
    return a1 <> a0 /\ r = c1;
  }
}.

module G2 (A : Adv) = {
  var s : secret

  proc main() : bool = {
    var a0, a1, c0, c1, r;
    RO.init();
    Log(RO).init();
    a0 <@ A(Log(RO)).pick();
    c0 <$ ddig;
    (a1, c1) <@ A(Log(RO)).choose(c0);
    r <$ ddig;
    s <$ dsecret;
    return a1 <> a0 /\ r = c1;
  }
}.

op bad (s : secret) (qs : (secret * action) list) = has (fun (x : secret * action) => x.`1 = s) qs.

section.

declare module A <: Adv {-RO, -Log, -G0, -G1, -G2}.

declare axiom A_pick_ll : forall (O <: Oracle {-A}), islossless A(O).pick.
declare axiom A_choose_ll : forall (O <: Oracle {-A}), islossless O.o => islossless A(O).choose.

lemma RO_o_ll : islossless RO.o.
proof. by proc; auto => />; rewrite ddig_ll. qed.

lemma Log_o_ll : islossless Log(RO).o.
proof. by proc; sp; if => //; call RO_o_ll; auto. qed.

(* G0 and G1 agree unless the adversary queried the secret. *)
lemma G0_G1 :
  equiv [G0(A).main ~ G1(A).main :
         ={glob A} ==> !bad G1.s{2} Log.qs{2} => ={res}].
proof.
proc; inline *.
wp; rnd; wp.
call (_: bad G1.s Log.qs,
         ={Log.qs} /\ G0.s{1} = G1.s{2} /\
         (forall (x : secret * action), x.`1 <> G1.s{2} => RO.m{1}.[x] = RO.m{2}.[x]) /\
         (forall (x : secret * action), x \in RO.m{1} => x.`1 = G0.s{1} => x = (G0.s{1}, G0.a{1}))).
+ exact A_choose_ll.
+ proc; inline *; sp; if => //.
  auto => /> &1 &2; rewrite /bad /=.
  smt(get_setE mem_set).
+ by move=> &2 _; exact Log_o_ll.
+ move=> &1; proc; inline *; sp; if; auto => />; smt(ddig_ll).
wp; rnd; wp; rnd; wp.
call (_: true).
auto => />.
move=> a0 s _ r0 _; rewrite mem_empty /=.
split; first by move=> _; smt(get_setE mem_set mem_empty emptyE).
move=> _ _ _ rL rR AL qsL mL AR qsR mR Hinv r1 _.
split => Hm Hnb; have [#] 5? := Hinv Hnb; smt(get_setE mem_set).
qed.

(* Moving the draw of the secret after the adversary changes nothing it can see. *)
lemma G1_G2 :
  equiv [G1(A).main ~ G2(A).main :
         ={glob A} ==> ={res} /\ bad G1.s{1} Log.qs{1} = bad G2.s{2} Log.qs{2}].
proof.
proc.
swap{1} 4 3.
rnd; rnd.
call (_: ={RO.m, Log.qs}); first by sim.
rnd.
call (_: true).
by inline *; auto.
qed.

(* In G1 the final digest is drawn after the adversary has fixed c1. *)
lemma G1_res &m : Pr[G1(A).main() @ &m : res] <= eps_d.
proof.
byphoare => //.
proc.
seq 6 : true 1%r eps_d 0%r 0%r => //.
rnd. skip => /> &hr.
+ apply (StdOrder.RealOrder.ler_trans (mu1 ddig c1{hr})); last exact ddig_le.
  by apply mu_le => /#.
move=> _; smt(ddig_le ge0_mu).
qed.

(* In G2 the secret is drawn after at most q queries have been logged. *)
lemma G2_bad &m : Pr[G2(A).main() @ &m : bad G2.s Log.qs] <= q%r * eps_s.
proof.
byphoare => //.
proc.
seq 6 : (size Log.qs <= q) 1%r (q%r * eps_s) 0%r 0%r => //.
+ rnd. skip => /> &hr Hsz.
  apply (StdOrder.RealOrder.ler_trans ((size Log.qs{hr})%r * eps_s)).
  + apply (mu_has_leM (fun s (x : secret * action) => x.`1 = s)) => x _ /=.
    apply (StdOrder.RealOrder.ler_trans (mu1 dsecret x.`1)); last exact dsecret_le.
    by apply mu_le => /#.
  smt(dsecret_le ge0_mu).
+ move=> _; smt(dsecret_le ge0_mu q_ge0).
hoare.
rnd; call (_: size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
rnd; call (_: size Log.qs <= q); inline *; auto => />; smt(q_ge0).
qed.

lemma win_bound &m :
  Pr[G0(A).main() @ &m : res] <= q%r * eps_s + eps_d.
proof.
have h01 : Pr[G0(A).main() @ &m : res] <= Pr[G1(A).main() @ &m : res \/ bad G1.s Log.qs].
+ by byequiv G0_G1 => /#.
have h12 : Pr[G1(A).main() @ &m : bad G1.s Log.qs] = Pr[G2(A).main() @ &m : bad G2.s Log.qs].
+ by byequiv G1_G2 => /#.
have hor : Pr[G1(A).main() @ &m : res \/ bad G1.s Log.qs]
        <= Pr[G1(A).main() @ &m : res] + Pr[G1(A).main() @ &m : bad G1.s Log.qs].
+ by rewrite Pr[mu_or]; smt(mu_bounded).
smt(G1_res G2_bad).
qed.

end section.
