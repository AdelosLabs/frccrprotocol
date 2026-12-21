(* FR-CCR: heads and commitments together, machine-checked in EasyCrypt (classical random oracle model).

   Setting. As in Attempts.ec, P attempts with independent secrets s_j are run in any order, interleaved. What is new
   is that every head h_j = H(s_j, (j, Hd)) is public from the start, as in the protocol, where heads are installed
   under the root at registration. The adversary may therefore test candidate secrets against heads at any time.
     o(x)          a hash query, heads or commitments (at most q in all);
     hd(j)         the head of attempt j;
     own(j, a)     the owner commits to a for open attempt j: c = H(s_j, (j, Ac a)). The owner may commit to
                   several actions for one attempt (several requests, several devices, a commitment that a fork
                   dropped and the wallet made again for another action); each is one call;
     put(j, c)     the adversary places a commitment for open attempt j (at most K in all);
     close(j)      attempt j closes and s_j is published;
     fin(j, a, s)  a reveal is checked, with a secret s of the adversary's choice (at most R reveals, for any
                   attempts, closed or not): the adversary wins if some reveal names a closed j with
                   H(s, (j, Hd)) = h_j, a none of the owner's actions for j, and H(s, (j, Ac a)) one of the
                   adversary's commitments for j.
   The reveal no longer has to use the true secret: a second secret that the head accepts (E_alt in the paper) is
   a win too, as is a true-secret opening of a planted commitment (E_pre and E_post).

   Theorem (win_bound). For every adversary, Pr[win] <= P * q * eps_s + (q + 2R) * (K + 1) * eps_d.

   The first term is a query that carries a secret before its attempt closes, whether it targets the head or a
   commitment. The second is a fresh oracle value that lands on a planted commitment of a closed attempt or on a
   head (each reveal makes two evaluations of its own, hence 2R). *)

require import AllCore List FSet FMap Finite Distr StdOrder StdBigop FelTactic PROM.
import StdOrder.RealOrder.

type secret, action, digest.

type tag = [Hd | Ac of action].

(* An oracle point: a secret, an attempt number, and either the head tag or a committed action. Heads and
   commitments are separated by the tag, as Enc separates them in the paper. *)
type input = secret * (int * tag).

op dsecret : secret distr.
op ddig    : digest distr.
op eps_s   : real.
op eps_d   : real.
op q       : int.
op P       : int.
op K       : int.
op R       : int.

axiom dsecret_ll : is_lossless dsecret.
axiom ddig_ll    : is_lossless ddig.
axiom dsecret_le : forall x, mu1 dsecret x <= eps_s.
axiom ddig_le    : forall x, mu1 ddig x <= eps_d.
axiom q_ge0      : 0 <= q.
axiom P_ge0      : 0 <= P.
axiom K_ge0      : 0 <= K.
axiom R_ge0      : 0 <= R.

lemma eps_s_ge0 : 0%r <= eps_s.
proof. by have := dsecret_le witness; smt(ge0_mu). qed.

lemma eps_d_ge0 : 0%r <= eps_d.
proof. by have := ddig_le witness; smt(ge0_mu). qed.

(* A list of distinct attempt numbers in [0, P) that misses some j in [0, P) is shorter than P. *)
lemma size_open (cl : int list) (j : int) :
  uniq cl => (forall i, i \in cl => 0 <= i < P) => 0 <= j < P => !(j \in cl) => size cl < P.
proof.
move=> Hu Hr Hj Hn.
have Hin : j \in iota_ 0 P by rewrite mem_iota /#.
have := uniq_leq_size cl (rem j (iota_ 0 P)) Hu _.
+ move=> i Hi; have Hij : j <> i by smt().
  by rewrite (mem_rem_neq j (iota_ 0 P) i Hij) mem_iota; smt().
by rewrite size_rem // size_iota; smt().
qed.


(* The secrets, as a random oracle from attempt numbers. *)
clone import FullRO as S with
  type in_t    <- int,
  type out_t   <- secret,
  op   dout    <- fun (_ : int) => dsecret,
  type d_in_t  <- unit,
  type d_out_t <- bool.

module type Oracle = {
  proc o(x : input) : digest
}.

module type AO = {
  proc o(x : input) : digest
  proc hd(j : int) : digest
  proc own(j : int, a : action) : digest
  proc put(j : int, c : digest) : unit
  proc close(j : int) : secret
  proc fin(j : int, a : action, s : secret) : unit
}.

module type Adv (O : AO) = {
  proc run() : unit
}.

module H : Oracle = {
  var m : (input, digest) fmap

  proc init() : unit = { m <- empty; }

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin m) { m.[x] <- r; }
    return oget m.[x];
  }
}.

(* The oracle programmed at every owner point of attempt j at secret s, where it does not already answer. *)
op prog (m : (input, digest) fmap) (s : secret) (j : int) (own : (int * tag, digest) fmap) : (input, digest) fmap =
  ofmap (SmtMap.offun (fun (x : input) => if x \in m then m.[x] else if x.`1 = s /\ x.`2.`1 = j then own.[x.`2] else None)).

lemma progE (m : (input, digest) fmap) s j own (x : input) :
  (prog m s j own).[x] = if x \in m then m.[x] else if x.`1 = s /\ x.`2.`1 = j then own.[x.`2] else None.
proof.
rewrite /prog getE ofmapK /= 2:SmtMap.getE 2:SmtMap.offunK //.
apply/finiteP => /=; exists (elems (fdom m) ++ map (fun t => (s, t)) (elems (fdom own))) => x0 /=.
rewrite SmtMap.getE SmtMap.offunK /= mem_cat -!memE !mem_fdom.
case: (x0 \in m) => //= _; case: (x0.`1 = s /\ x0.`2.`1 = j) => //= -[Hs _] Ho.
apply/mapP; exists x0.`2; rewrite -memE mem_fdom domE Ho /=; smt().
qed.

lemma mem_prog (m : (input, digest) fmap) s j own (x : input) :
  x \in prog m s j own <=> x \in m \/ (x.`1 = s /\ x.`2.`1 = j /\ x.`2 \in own).
proof. rewrite !domE progE; case: (m.[x] = None) => Hx; rewrite /dom /= Hx //=; smt(). qed.

(* own maps each owner point (j, Hd) and every (j, Ac a) the owner committed to its digest: an owner may commit
   to several actions for one attempt (several requests, several devices, a commitment dropped by a fork). *)
module V = {
  var own   : (int * tag, digest) fmap
  var cl    : int list
  var coms  : (int * digest) list
  var flag1 : bool
  var win   : bool
  var nf    : int
}.

(* The hash with ghost bookkeeping: bad2 is set when a fresh value is one of the adversary's commitments for a
   closed attempt at that point's attempt, or is the head of that attempt at a head point. *)
module HI : Oracle = {
  var bad2 : bool
  var cnt  : int

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin H.m) {
      H.m.[x] <- r;
      if ((x.`2.`1 \in V.cl /\ (x.`2.`1, r) \in V.coms) \/ (x.`2.`2 = Hd /\ V.own.[x.`2] = Some r)) { bad2 <- true; }
    }
    cnt <- cnt + 1;
    return oget H.m.[x];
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

(* The real oracles. *)
module O0 (G : RO) : AO = {
  proc o(x : input) : digest = {
    var r;
    r <@ Log(H).o(x);
    return r;
  }

  proc hd(j : int) : digest = {
    return oget V.own.[(j, Hd)];
  }

  proc own(j : int, a : action) : digest = {
    var s, c;
    c <- witness;
    if (0 <= j < P /\ (j, Ac a) \notin V.own /\ !(j \in V.cl)) {
      s <@ G.get(j);
      c <@ H.o((s, (j, Ac a)));
      V.own.[(j, Ac a)] <- c;
    }
    return c;
  }

  proc put(j : int, c : digest) : unit = {
    if (0 <= j < P /\ !(j \in V.cl) /\ size V.coms < K) { V.coms <- (j, c) :: V.coms; }
  }

  proc close(j : int) : secret = {
    var s;
    s <- witness;
    if (0 <= j < P /\ !(j \in V.cl)) {
      s <@ G.get(j);
      V.cl <- j :: V.cl;
    }
    return s;
  }

  proc fin(j : int, a : action, s : secret) : unit = {
    var hv, r;
    if (V.nf < R) {
      V.nf <- V.nf + 1;
      if (j \in V.cl) {
        hv <@ H.o((s, (j, Hd)));
        r <@ H.o((s, (j, Ac a)));
        V.win <- V.win \/ (V.own.[(j, Hd)] = Some hv /\ (j, Ac a) \notin V.own /\ (j, r) \in V.coms);
      }
    }
  }
}.

(* Owner values are fresh; the oracle is programmed at every owner point of an attempt when it closes. *)
module OA (G : RO) : AO = {
  proc o(x : input) : digest = {
    var r;
    r <@ Log(HI).o(x);
    return r;
  }

  proc hd(j : int) : digest = {
    return oget V.own.[(j, Hd)];
  }

  proc own(j : int, a : action) : digest = {
    var c;
    c <- witness;
    if (0 <= j < P /\ (j, Ac a) \notin V.own /\ !(j \in V.cl)) {
      G.sample(j);
      c <$ ddig;
      V.own.[(j, Ac a)] <- c;
    }
    return c;
  }

  proc put(j : int, c : digest) : unit = {
    if (0 <= j < P /\ !(j \in V.cl) /\ size V.coms < K) { V.coms <- (j, c) :: V.coms; }
  }

  proc close(j : int) : secret = {
    var s;
    s <- witness;
    if (0 <= j < P /\ !(j \in V.cl)) {
      s <@ G.get(j);
      if (s \in map fst Log.qs) { V.flag1 <- true; }
      H.m <- prog H.m s j V.own;
      V.cl <- j :: V.cl;
    }
    return s;
  }

  proc fin(j : int, a : action, s : secret) : unit = {
    var hv, r;
    if (V.nf < R) {
      V.nf <- V.nf + 1;
      if (j \in V.cl) {
        hv <@ HI.o((s, (j, Hd)));
        r <@ HI.o((s, (j, Ac a)));
        V.win <- V.win \/ (V.own.[(j, Hd)] = Some hv /\ (j, Ac a) \notin V.own /\ (j, r) \in V.coms);
      }
    }
  }
}.

(* Registration: every secret is drawn and every head published before the adversary runs. *)
module D0 (B : Adv) (G : RO) = {
  proc distinguish(u : unit) : bool = {
    var i, s, h;
    H.init();
    Log(H).init();
    V.own <- empty; V.cl <- []; V.coms <- [];
    V.flag1 <- false; V.win <- false; V.nf <- 0;
    HI.bad2 <- false; HI.cnt <- 0;
    i <- 0;
    while (i < P) {
      s <@ G.get(i);
      h <@ H.o((s, (i, Hd)));
      V.own.[(i, Hd)] <- h;
      i <- i + 1;
    }
    B(O0(G)).run();
    return V.win;
  }
}.

module DA (B : Adv) (G : RO) = {
  proc distinguish(u : unit) : bool = {
    var i, h;
    H.init();
    Log(HI).init();
    V.own <- empty; V.cl <- []; V.coms <- [];
    V.flag1 <- false; V.win <- false; V.nf <- 0;
    HI.bad2 <- false; HI.cnt <- 0;
    i <- 0;
    while (i < P) {
      G.sample(i);
      h <$ ddig;
      V.own.[(i, Hd)] <- h;
      i <- i + 1;
    }
    B(OA(G)).run();
    return V.win;
  }
}.

(* Runs the adversary, then closes every attempt that is still open. The reveal has been checked by then. *)
module W (B : Adv) (O : AO) = {
  proc run() : unit = {
    var i, s;
    B(O).run();
    i <- 0;
    while (i < P) {
      s <@ O.close(i);
      i <- i + 1;
    }
  }
}.

(* DA on lazily sampled secrets, written out flat for the failure-event tactic. *)
module GB (B : Adv) = {
  proc main() : bool = {
    var i, h;
    LRO.init();
    H.init();
    Log(HI).init();
    V.own <- empty; V.cl <- []; V.coms <- [];
    V.flag1 <- false; V.win <- false; V.nf <- 0;
    HI.bad2 <- false; HI.cnt <- 0;
    i <- 0;
    while (i < P) {
      h <$ ddig;
      V.own.[(i, Hd)] <- h;
      i <- i + 1;
    }
    B(OA(LRO)).run();
    return V.win;
  }
}.

(* Some logged query carries the secret of an attempt that is sampled and still open. *)
op touched (sm : (int, secret) fmap) (cl : int list) (qs : input list) =
  has (fun (x : input) => exists j, j \in sm /\ !(j \in cl) /\ x.`1 = oget sm.[j]) qs.

(* x is an owner point of an open attempt, at its true secret. *)
op openown (sm : (int, secret) fmap) (own : (int * tag, digest) fmap) (cl : int list) (x : input) =
  x.`2 \in own /\ !(x.`2.`1 \in cl) /\ x.`2.`1 \in sm /\ x.`1 = oget sm.[x.`2.`1].

lemma openown_touched (sm : (int, secret) fmap) own cl (x : input) qs :
  openown sm own cl x => touched sm cl (x :: qs).
proof. by rewrite /openown /touched /= => -[_ [Hc [Hs Hx]]]; left; exists x.`2.`1. qed.

lemma touched_cons (sm : (int, secret) fmap) cl (x : input) qs :
  touched sm cl qs => touched sm cl (x :: qs).
proof. by rewrite /touched /= => ->. qed.

lemma touched_grow (sm : (int, secret) fmap) cl (qs : input list) (j : int) (s : secret) :
  touched sm cl qs => j \notin sm => touched sm.[j <- s] cl qs.
proof.
rewrite /touched !hasP => -[x [Hx [i [Hi [Hc Hs]]]]] Hj; exists x; split => //.
by exists i; rewrite mem_set Hi /= get_setE; smt().
qed.

lemma touched_close (sm : (int, secret) fmap) cl (qs : input list) (j : int) :
  touched sm cl qs => j \in sm => !(oget sm.[j] \in map fst qs) => touched sm (j :: cl) qs.
proof.
rewrite /touched !hasP => -[x [Hx [i [Hi [Hc Hs]]]]] Hj Hn; exists x; split => //.
exists i; rewrite Hi /=; split; last done.
case: (i = j) => // Hij; apply Hn; rewrite -Hij -Hs; exact (map_f fst).
qed.

lemma openown_close (sm : (int, secret) fmap) own cl (j : int) (x : input) :
  openown sm own (j :: cl) x = (openown sm own cl x /\ x.`2.`1 <> j).
proof. by rewrite /openown /=; smt(). qed.

lemma openown_closed (sm : (int, secret) fmap) own cl (x : input) :
  x.`2.`1 \in cl => !openown sm own cl x.
proof. by rewrite /openown => ->. qed.

lemma openown_add (sm : (int, secret) fmap) own cl (j : int) (t : tag) (c : digest) (x : input) :
  openown sm own.[(j, t) <- c] cl x =
  (if x.`2 = (j, t) then !(j \in cl) /\ j \in sm /\ x.`1 = oget sm.[j] else openown sm own cl x).
proof. by rewrite /openown mem_set; smt(). qed.

section.

declare module B <: Adv {-RO, -LRO, -FRO, -H, -HI, -Log, -V}.

declare axiom B_ll (O <: AO {-B}) :
  islossless O.o => islossless O.hd => islossless O.own => islossless O.put => islossless O.close =>
  islossless O.fin => islossless B(O).run.

(* Invariant of the up-to-bad step: equal views; the real oracle agrees with the programmed one except at the owner
   points of open attempts, where it holds the owner's values; every point the programmed oracle knows was logged or
   belongs to a closed attempt; owner points belong to attempts in range. *)
op inv (m1 m2 : (input, digest) fmap) (sm : (int, secret) fmap) (own : (int * tag, digest) fmap)
       (cl : int list) (qs : input list) =
  (forall (j : int), 0 <= j < P => j \in sm /\ (j, Hd) \in own) /\
  (forall (t : int * tag), t \in own => 0 <= t.`1 < P) /\
  (forall (j : int), j \in cl => 0 <= j < P) /\
  (forall (x : input), m1.[x] = if openown sm own cl x then own.[x.`2] else m2.[x]) /\
  (forall (x : input), x \in m2 => x \in qs \/ x.`2.`1 \in cl).

lemma G0_GA :
  equiv [MainD(D0(B), RO).distinguish ~ MainD(DA(B), RO).distinguish :
         ={glob B, arg} ==> !(V.flag1{2} \/ touched RO.m{2} V.cl{2} Log.qs{2}) => ={res}].
proof.
proc; inline D0(B, RO).distinguish DA(B, RO).distinguish.
wp.
call (_: V.flag1 \/ touched RO.m V.cl Log.qs,
  ={Log.qs, V.own, V.cl, V.coms, V.win, V.nf, RO.m} /\
  inv H.m{1} H.m{2} RO.m{2} V.own{2} V.cl{2} Log.qs{2}).
+ exact B_ll.
(* o *)
+ proc; inline *; sp; if => //; auto => />.
  move=> &1 &2 Hnb Hr Hown Hcl Hm Hr2 _ r _.
  have Heq : !touched RO.m{2} V.cl{2} (x{2} :: Log.qs{2}) => H.m{1}.[x{2}] = H.m{2}.[x{2}].
  + move=> Ht; rewrite Hm; have -> // : !openown RO.m{2} V.own{2} V.cl{2} x{2}.
    by apply/negP => Ho; apply Ht; exact (openown_touched _ _ _ _ Log.qs{2} Ho).
  have Hup : forall (y : input), y <> x{2} => H.m{1}.[y] = if openown RO.m{2} V.own{2} V.cl{2} y then V.own{2}.[y.`2] else H.m{2}.[y].
  + by move=> y _; apply Hm.
  smt(get_setE domE).
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(ddig_ll).
+ by move=> _; proc; inline *; sp; if; auto; smt(ddig_ll touched_cons).
(* hd *)
+ by proc; auto.
+ by move=> &2 _; proc; auto.
+ by move=> _; proc; auto.
(* own *)
+ proc; inline *; sp; if => //; auto => />.
  move=> &1 &2 Hnb Hr Hown Hcl Hm Hr2 Hj0 HjP Hna Hjc rL _.
  have [Hin _] := Hr j{2} _; first done.
  have Hx : (oget RO.m{2}.[j{2}], (j{2}, Ac a{2})) \notin H.m{1}.
  + rewrite domE Hm.
    have -> /= : !openown RO.m{2} V.own{2} V.cl{2} (oget RO.m{2}.[j{2}], (j{2}, Ac a{2})) by rewrite /openown Hna.
    have Hnd : (oget RO.m{2}.[j{2}], (j{2}, Ac a{2})) \notin H.m{2}.
    + apply/negP => Hd; apply Hnb; right.
      have := Hr2 _ Hd; rewrite Hjc /= => Hq.
      by rewrite /touched hasP; exists (oget RO.m{2}.[j{2}], (j{2}, Ac a{2})); rewrite Hq /=; exists j{2}.
    smt(domE).
  rewrite Hin /=.
  move=> r _; rewrite Hx /= get_set_sameE /=.
  split; first by move=> j0 Ha0 Hb0; rewrite mem_set; smt().
  split; first by move=> t; rewrite mem_set => -[Ht | ->]; smt().
  move=> x1; rewrite openown_add !get_setE.
  case: (x1 = (oget RO.m{2}.[j{2}], (j{2}, Ac a{2}))) => [-> /= | Hne]; first by rewrite Hjc Hin.
  rewrite Hm.
  case: (x1.`2 = (j{2}, Ac a{2})) => Hx2 /=.
  + have -> /= : !(x1.`1 = oget RO.m{2}.[j{2}]) by move: Hne Hx2; case: x1 => u [] /#.
    by have -> : !openown RO.m{2} V.own{2} V.cl{2} x1 by rewrite /openown Hx2 Hna.
  done.
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(ddig_ll dsecret_ll).
+ move=> _; proc; inline *; sp; if; auto => />.
  move=> &hr Hb _ _ _ _; split; first exact dsecret_ll.
  move=> _ v _ _; split; last by move=> _; exact ddig_ll.
  move=> Hj; split; first exact ddig_ll.
  move=> _ c _ _; case: Hb => [-> // | Ht]; right; exact touched_grow.
(* put *)
+ by proc; auto => />.
+ by move=> &2 _; proc; auto.
+ by move=> _; proc; auto.
(* close *)
+ proc; inline *; sp; if => //; auto => />.
  move=> &1 &2 Hnb Hr Hown Hcl Hm Hr2 Hj0 HjP Hjc rL _.
  have [Hin Hhd] := Hr j{2} _; first done.
  rewrite Hin /=.
  pose s := oget RO.m{2}.[j{2}].
  move=> Hnq.
  have Hfree : forall t, (s, (j{2}, t)) \notin H.m{2}.
  + move=> t; apply/negP => Hd; case: (Hr2 _ Hd) => [Hq | Hc]; last smt().
    by apply Hnq; exact (map_f fst _ _ Hq).
  move=> _; split; first smt().
  split; last by move=> x0; rewrite mem_prog /=; smt().
  move=> x0; rewrite openown_close progE Hm.
  have Hdm : forall (y : input), (if y \in H.m{2} then H.m{2}.[y] else None) = H.m{2}.[y] by smt(domE).
  case: (x0.`2.`1 = j{2}) => Hi /=; last by rewrite Hdm; smt().
  case: (x0.`1 = s) => Hs /=; last first.
  + have -> /= : !openown RO.m{2} V.own{2} V.cl{2} x0 by rewrite /openown Hi -/s Hs.
    by rewrite Hdm.
  have Hx : x0 = (s, (j{2}, x0.`2.`2)) by move: Hs Hi; case: x0 => u [k t] /= -> ->.
  have Hn : x0 \notin H.m{2} by rewrite Hx; exact Hfree.
  rewrite Hn /=; case: (x0.`2 \in V.own{2}) => Ho.
  + by have -> : openown RO.m{2} V.own{2} V.cl{2} x0 by rewrite /openown Ho Hi Hjc Hin -/s Hs.
  have -> /= : !openown RO.m{2} V.own{2} V.cl{2} x0 by rewrite /openown Ho.
  by move: Hn Ho; rewrite !domE => /= -> ->.
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(dsecret_ll).
+ move=> _; proc; inline *; sp; if; auto => />.
  move=> &hr Hb _ _ _; split; first exact dsecret_ll.
  move=> _ v _ _; split.
  + move=> Hj Hn; case: Hb => [-> // | Ht]; right.
    by apply touched_close; [exact touched_grow | rewrite mem_set | done].
  move=> Hj Hn; by case: Hb => [-> // | Ht]; right; apply touched_close.
(* fin *)
+ proc; inline *; sp; if => //; sp; if => //; wp; rnd; wp; rnd; auto => />.
  move=> &1 &2 fd Hnb Hr Hown Hcl Hm Hr2 Hfd Hjc r0 _.
  have Hj : forall (t : tag) (u : secret), H.m{1}.[(u, (j{2}, t))] = H.m{2}.[(u, (j{2}, t))].
  + by move=> t u; rewrite Hm (openown_closed _ _ _ (u, (j{2}, t))).
  have Hjd : forall (t : tag) (u : secret), (u, (j{2}, t)) \in H.m{1} <=> (u, (j{2}, t)) \in H.m{2}.
  + by move=> t u; rewrite !domE Hj.
  have Hm' : forall (y : input) (v : digest) (t : tag), H.m{1}.[(s{2}, (j{2}, t)) <- v].[y] =
      if openown RO.m{2} V.own{2} V.cl{2} y then V.own{2}.[y.`2] else H.m{2}.[(s{2}, (j{2}, t)) <- v].[y].
  + move=> y v t; rewrite !get_setE; case: (y = (s{2}, (j{2}, t))) => [-> | _]; last exact Hm.
    by rewrite (openown_closed _ _ _ (s{2}, (j{2}, t))).
  smt(get_setE mem_set domE).
+ by move=> &2 _; proc; inline *; sp; if; [sp; if; auto; smt(ddig_ll) | auto].
+ by move=> _; proc; inline *; sp; if; [sp; if; auto; smt(ddig_ll) | auto].
(* registration *)
inline *; wp.
while (={i, RO.m, V.own} /\ 0 <= i{2} <= P /\
  (forall (j : int), j \in RO.m{2} <=> 0 <= j < i{2}) /\
  (forall (t : int * tag), t \in V.own{2} <=> (0 <= t.`1 < i{2} /\ t.`2 = Hd)) /\
  H.m{2} = empty /\
  (forall (x : input), H.m{1}.[x] =
     if x.`2.`2 = Hd /\ 0 <= x.`2.`1 < i{2} /\ x.`1 = oget RO.m{2}.[x.`2.`1] then V.own{2}.[x.`2] else None)).
+ wp; rnd; wp; rnd; auto => /> &1 &2 Hi0 _ Hr Ho Hm HiP r0 _.
  have Hn : i{2} \notin RO.m{2} by smt().
  rewrite Hn /= get_set_sameE /=.
  have Hn1 : (r0, (i{2}, Hd)) \notin H.m{1} by rewrite domE Hm /=; smt().
  rewrite Hn1 /= => r1 _; rewrite get_set_sameE /=.
  do! split; 1..4: smt(mem_set).
  move=> x; rewrite !get_setE.
  case: (x = (r0, (i{2}, Hd))) => [-> /= | Hne]; first smt().
  rewrite Hm; case: (x.`2.`1 = i{2}) => Hxi.
  + by move: Hne Hxi; case: x => u [k t] /= /#.
  smt().
auto => />; split; first smt(P_ge0 mem_empty).
move=> hm own rm i Hlt _ Hi0 HiP Hr Ho Hm.
have Hi : i = P by smt().
split; last smt().
move=> _; split; first smt().
split; first smt().
split; last smt(mem_empty).
by move=> x; rewrite Hm emptyE /openown /=; smt(mem_empty).
qed.

lemma GA_GB &m :
  Pr[MainD(DA(B), RO).distinguish() @ &m : V.flag1 \/ HI.bad2] =
  Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1 \/ HI.bad2].
proof.
byequiv (FullEager.RO_LRO (DA(B)) _) => //; last by move=> _; exact dsecret_ll.
qed.

lemma DA_GB : equiv [MainD(DA(B), LRO).distinguish ~ GB(B).main :
  ={glob B} ==> ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt}].
proof.
proc; inline MainD(DA(B), LRO).distinguish DA(B, LRO).distinguish; wp.
call (_: ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt}); try by sim.
while (={i, V.own}); first by inline *; auto.
by inline *; auto.
qed.

lemma GB_flag1 &m :
  Pr[GB(B).main() @ &m : V.flag1] <= P%r * (q%r * eps_s).
proof.
have -> : Pr[GB(B).main() @ &m : V.flag1] = Pr[GB(B).main() @ &m : V.flag1 /\ size V.cl <= P].
+ byequiv (_: ={glob B} ==> ={V.flag1, V.cl} /\ uniq V.cl{2} /\ forall (i : int), i \in V.cl{2} => 0 <= i < P) => //.
  + proc; call (_: ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt} /\ uniq V.cl{2} /\
                   forall (i : int), i \in V.cl{2} => 0 <= i < P).
    + by proc; inline *; sp; if => //; auto.
    + by proc; auto.
    + by proc; inline *; sp; if => //; auto.
    + by proc; auto.
    + by proc; inline *; sp; if => //; auto => />; smt().
    + by proc; inline *; sp; if => //; sp; if => //; auto.
    by while (={i, V.own}); [auto | inline *; auto].
  move=> &1 &2 [[Hf Hc] [Hu Hr]].
  have := uniq_leq_size V.cl{2} (iota_ 0 P) Hu _; first by move=> i /Hr; rewrite mem_iota.
  rewrite size_iota; smt(P_ge0).
fel 13 (size V.cl) (fun _ => q%r * eps_s) P V.flag1
    [OA(LRO).close : (0 <= j < P /\ !(j \in V.cl)); Log(HI).o : false]
    ((forall (i : int), i \in RO.m => i \in V.cl) /\ size Log.qs <= q) => //.
+ by rewrite Bigreal.sumri_const; first exact P_ge0.
+ by inline *; wp; while (true); auto => />; smt(q_ge0 mem_empty).
+ bypr => &hr; split => //; smt(q_ge0 eps_s_ge0).
+ by move=> b c; proc; inline *; sp; if; auto; smt(size_ge0).
+ proc; rcondt 2; first by auto.
  inline *; wp.
  rnd (fun r => r \in map fst Log.qs).
  + wp; skip => &hr Hpre /=.
    have Hjm : j{hr} \notin RO.m{hr} by smt().
    have Hq : size Log.qs{hr} <= q by smt().
    have Hf : !V.flag1{hr} by smt().
    split.
    + have := mu_mem_le_mu1 dsecret (map fst Log.qs{hr}) eps_s dsecret_le.
      rewrite size_map => Hm; apply (ler_trans _ _ _ Hm).
      by apply ler_wpmul2r; [exact eps_s_ge0 | smt()].
    move=> _ v _; rewrite Hjm /= get_set_sameE /=; smt().
  by move=> _; smt(q_ge0 eps_s_ge0).
+ move=> c; proc; rcondt 2; first by auto.
  by inline *; auto; smt(mem_set).
by move=> b c; proc; rcondf 2; [by auto | auto].
qed.

lemma GB_cnt : hoare [GB(B).main : true ==> HI.cnt <= q + 2 * R].
proof.
proc.
call (_: HI.cnt <= size Log.qs + 2 * V.nf /\ size Log.qs <= q /\ 0 <= V.nf <= R).
+ by proc; inline *; sp; if; auto; smt(size_ge0).
+ by proc; auto.
+ by proc; inline *; sp; if; auto.
+ by proc; auto.
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; sp; if; [sp; if; auto; smt() | auto].
inline *; wp; while (true); auto => />; smt(q_ge0 R_ge0).
qed.

lemma GB_bad2 &m :
  Pr[GB(B).main() @ &m : HI.bad2] <= (q + 2 * R)%r * ((K + 1)%r * eps_d).
proof.
have -> : Pr[GB(B).main() @ &m : HI.bad2] = Pr[GB(B).main() @ &m : HI.bad2 /\ HI.cnt <= q + 2 * R].
+ by byequiv (_: ={glob B} ==> ={HI.bad2, HI.cnt} /\ HI.cnt{2} <= q + 2 * R) => //; conseq (_: _ ==> ={HI.bad2, HI.cnt}) _ GB_cnt => //; sim.
fel 13 HI.cnt (fun _ => (K + 1)%r * eps_d) (q + 2 * R) HI.bad2
    [HI.o : true; OA(LRO).put : false]
    (size V.coms <= K) => //.
+ by rewrite Bigreal.sumri_const; [smt(q_ge0 R_ge0) | done].
+ by inline *; wp; while (true); auto => />; smt(K_ge0).
+ proc; wp; rnd (fun r => (x.`2.`1 \in V.cl /\ (x.`2.`1, r) \in V.coms) \/ (x.`2.`2 = Hd /\ V.own.[x.`2] = Some r)).
  + skip => &hr Hpre /=.
    split.
    + have Hle := mu_le ddig (fun r => (x{hr}.`2.`1 \in V.cl{hr} /\ (x{hr}.`2.`1, r) \in V.coms{hr}) \/
                                      (x{hr}.`2.`2 = Hd /\ V.own{hr}.[x{hr}.`2] = Some r))
                            (mem (oget V.own{hr}.[x{hr}.`2] :: map snd V.coms{hr})) _.
      + by move=> r _ /= [[_ Hr] | [_ Hr]]; [right; apply (map_f snd _ _ Hr) | left; rewrite Hr].
      have := mu_mem_le_mu1 ddig (oget V.own{hr}.[x{hr}.`2] :: map snd V.coms{hr}) eps_d ddig_le.
      rewrite /= size_map => Hm; apply (ler_trans _ _ _ Hle); apply (ler_trans _ _ _ Hm).
      by apply ler_wpmul2r; [exact eps_d_ge0 | smt()].
    smt().
  by move=> _; smt(K_ge0 eps_d_ge0).
+ by move=> c; proc; auto => /> &hr; smt().
+ by bypr => &hr; split => //; smt(K_ge0 eps_d_ge0).
by move=> b c; proc; auto; smt(size_ge0).
qed.

(* In the programmed game a win needs flag1 or bad2. A reveal with the true secret opens a commitment that was
   never the owner's; a reveal with another secret needs a fresh value equal to the head. *)
lemma GA_win : hoare [MainD(DA(B), RO).distinguish : true ==> V.win => V.flag1 \/ HI.bad2].
proof.
proc; inline DA(B, RO).distinguish; wp.
call (_: (forall (j : int), 0 <= j < P => j \in RO.m) /\
         (forall (j : int), j \in V.cl => 0 <= j < P) /\
         (forall (x : input), x \in H.m => x \in Log.qs \/ x.`2.`1 \in V.cl) /\
         (forall (x : input), x \in H.m => x.`2.`2 = Hd => V.own.[x.`2] = H.m.[x] =>
             x.`1 = oget RO.m.[x.`2.`1] \/ V.flag1 \/ HI.bad2) /\
         (forall (x : input) (a : action), x \in H.m => x.`2.`1 \in V.cl => x.`1 = oget RO.m.[x.`2.`1] =>
             x.`2.`2 = Ac a => (x.`2.`1, Ac a) \notin V.own => (x.`2.`1, oget H.m.[x]) \in V.coms =>
             V.flag1 \/ HI.bad2) /\
         (V.win => V.flag1 \/ HI.bad2)).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
+ by proc; auto.
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
+ proc; auto => />; smt().
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set map_f progE mem_prog domE).
+ proc; inline *; sp; if; [sp; if; auto => />; smt(get_setE mem_set) | auto].
inline *; wp.
while ((forall (j : int), 0 <= j < i => j \in RO.m) /\ H.m = empty /\ V.cl = [] /\ !V.win).
+ by auto => />; smt(mem_set).
by auto => />; smt(mem_empty).
qed.

lemma GA_bound &m :
  Pr[MainD(DA(B), RO).distinguish() @ &m : V.flag1 \/ HI.bad2]
  <= P%r * (q%r * eps_s) + (q + 2 * R)%r * ((K + 1)%r * eps_d).
proof.
rewrite (GA_GB &m) Pr[mu_or].
have Hf : Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1] = Pr[GB(B).main() @ &m : V.flag1] by byequiv DA_GB.
have Hb : Pr[MainD(DA(B), LRO).distinguish() @ &m : HI.bad2] = Pr[GB(B).main() @ &m : HI.bad2] by byequiv DA_GB.
have := GB_flag1 &m; have := GB_bad2 &m.
smt(mu_bounded).
qed.

lemma G0_le &m :
  Pr[MainD(D0(B), RO).distinguish() @ &m : res]
  <= Pr[MainD(DA(B), RO).distinguish() @ &m : res \/ V.flag1 \/ touched RO.m V.cl Log.qs].
proof. by byequiv G0_GA => // /#. qed.

end section.

section.

declare module B <: Adv {-RO, -LRO, -FRO, -H, -HI, -Log, -V}.

declare axiom B_ll (O <: AO {-B}) :
  islossless O.o => islossless O.hd => islossless O.own => islossless O.put => islossless O.close =>
  islossless O.fin => islossless B(O).run.

local lemma W_ll (O <: AO {-B}) :
  islossless O.o => islossless O.hd => islossless O.own => islossless O.put => islossless O.close =>
  islossless O.fin => islossless W(B, O).run.
proof.
move=> Ho Hh Hw Hp Hc Hf; proc.
while (true) (P - i); first by move=> z; wp; call Hc; auto => /#.
by wp; call (B_ll O Ho Hh Hw Hp Hc Hf); auto => /#.
qed.

local lemma D0_W &m :
  Pr[MainD(D0(B), RO).distinguish() @ &m : res] = Pr[MainD(D0(W(B)), RO).distinguish() @ &m : res].
proof.
byequiv => //; proc; inline D0(B, RO).distinguish D0(W(B), RO).distinguish W(B, O0(RO)).run; wp.
while{2} (V.win{1} = V.win{2}) (P - i0{2}).
+ move=> &1 z; wp; inline *; sp; if; auto; smt(dsecret_ll).
wp; call (_: ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt}); try by sim.
while (={i, RO.m, H.m, V.own}); first by sim.
by inline *; auto => /#.
qed.

local lemma GA_W : hoare [MainD(DA(W(B)), RO).distinguish :
  true ==> !touched RO.m V.cl Log.qs /\ res = V.win].
proof.
proc; inline DA(W(B), RO).distinguish W(B, OA(RO)).run; wp.
while ((forall (j : int), j \in RO.m => 0 <= j < P) /\ 0 <= i0 /\ forall (k : int), 0 <= k < i0 => k \in V.cl).
+ inline *; sp; if; auto => />; smt(mem_set).
wp; call (_: forall (j : int), j \in RO.m => 0 <= j < P).
+ by proc; inline *; sp; if; auto.
+ by proc; auto.
+ proc; inline *; sp; if; auto => />; smt(mem_set).
+ by proc; auto.
+ proc; inline *; sp; if; auto => />; smt(mem_set).
+ proc; inline *; sp; if; [sp; if; auto => />; smt(mem_set) | auto].
inline *; wp; while ((forall (j : int), j \in RO.m => 0 <= j < P) /\ 0 <= i).
+ by auto => />; smt(mem_set).
auto => />; split; first smt(mem_empty).
move=> m i _ Hm _ qs cl m0 Hm0; split; first smt().
move=> cl0 m1 i0 Hi Hm1 Hi0 Hk; rewrite /touched hasPn => x _ /=; smt().
qed.

lemma win_bound &m :
  Pr[MainD(D0(B), RO).distinguish() @ &m : res]
  <= P%r * (q%r * eps_s) + (q + 2 * R)%r * ((K + 1)%r * eps_d).
proof.
rewrite (D0_W &m).
have Hl := G0_le (W(B)) W_ll &m.
have Hg := GA_bound (W(B)) W_ll &m.
have : Pr[MainD(DA(W(B)), RO).distinguish() @ &m : res \/ V.flag1 \/ touched RO.m V.cl Log.qs]
       <= Pr[MainD(DA(W(B)), RO).distinguish() @ &m : V.flag1 \/ HI.bad2].
+ byequiv (_: ={glob W(B), arg} ==> ={res, V.flag1, HI.bad2, RO.m, V.cl, Log.qs, V.win} /\
              (!touched RO.m{1} V.cl{1} Log.qs{1} /\ res{1} = V.win{1}) /\ (V.win{1} => V.flag1{1} \/ HI.bad2{1})) => //.
  + conseq (_: ={glob W(B), arg} ==> ={res, V.flag1, HI.bad2, RO.m, V.cl, Log.qs, V.win}) GA_W (GA_win (W(B)) W_ll) => //.
    by sim.
  smt().
smt().
qed.

end section.
