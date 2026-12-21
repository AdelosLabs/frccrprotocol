(* FR-CCR, the commitment hop with interleaved attempts, machine-checked in EasyCrypt
   (classical random oracle model).

   Setting. There are P attempts, each with its own secret s_j drawn independently from dsecret. The adversary
   schedules everything, in any order and interleaved across attempts:
     o(x)        a hash query (at most q in all);
     own(j, a)   the owner commits to action a for open attempt j (once per attempt): c_j = H(s_j, (j, a));
     put(j, c)   the adversary places a commitment c for open attempt j (at most K in all);
     close(j)    attempt j closes and its secret is published;
     fin(j, a)   one reveal is checked: it wins if j is closed, a is not the owner's action for j, and
                 H(s_j, (j, a)) is one of the adversary's commitments for j.
   A secret is drawn the first time it is needed. This is the same distribution as drawing all of them at the start,
   and the proof itself moves between the two with EasyCrypt's PROM library.

   Theorem (win_bound). For every adversary, Pr[win] <= P * q * eps_s + (q + 1) * K * eps_d.

   Proof route. G0_GA: the owner's commitment becomes a fresh value and the oracle is programmed at close, equal
   up to a query that carried an open attempt's secret. GA_GB: secrets drawn lazily (PROM). GB_flag1: a closing
   secret was already queried, at most P * q * eps_s. GB_bad2: a fresh hash of a closed attempt lands on a planted
   commitment, at most (q + 1) * K * eps_d. GA_win: a win in the programmed game needs one of the two. The wrapper
   W closes every attempt at the end, which removes the open-secret case without changing the win.

   This supersedes Opening.ec, where every attempt had to finish committing before any secret was revealed. *)

require import AllCore List FMap Distr StdOrder StdBigop FelTactic PROM.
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
  proc own(j : int, a : action) : digest
  proc put(j : int, c : digest) : unit
  proc close(j : int) : secret
  proc fin(j : int, a : action) : unit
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

module V = {
  var acts  : (int, action) fmap
  var cs    : (int, digest) fmap
  var cl    : int list
  var coms  : (int * digest) list
  var flag1 : bool
  var win   : bool
  var fdone : bool
}.

(* The hash with ghost bookkeeping: bad2 is set when a fresh value, at a point of a closed attempt, is one of the
   adversary's commitments for that attempt. *)
module HI : Oracle = {
  var bad2 : bool
  var cnt  : int

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin H.m) {
      H.m.[x] <- r;
      if (x.`2.`1 \in V.cl /\ (x.`2.`1, r) \in V.coms) { bad2 <- true; }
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

  proc own(j : int, a : action) : digest = {
    var s, c;
    c <- witness;
    if (0 <= j < P /\ j \notin V.acts /\ !(j \in V.cl)) {
      s <@ G.get(j);
      c <@ H.o((s, (j, a)));
      V.acts.[j] <- a;
      V.cs.[j] <- c;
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

  proc fin(j : int, a : action) : unit = {
    var s, r;
    if (!V.fdone) {
      V.fdone <- true;
      if (j \in V.cl) {
        s <@ G.get(j);
        r <@ H.o((s, (j, a)));
        V.win <- V.acts.[j] <> Some a /\ (j, r) \in V.coms;
      }
    }
  }
}.

(* The owner's commitment is a fresh value; the oracle is programmed when the attempt closes. *)
module OA (G : RO) : AO = {
  proc o(x : input) : digest = {
    var r;
    r <@ Log(HI).o(x);
    return r;
  }

  proc own(j : int, a : action) : digest = {
    var c;
    c <- witness;
    if (0 <= j < P /\ j \notin V.acts /\ !(j \in V.cl)) {
      G.sample(j);
      c <$ ddig;
      V.acts.[j] <- a;
      V.cs.[j] <- c;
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
      if (j \in V.acts) {
        if ((s, (j, oget V.acts.[j])) \notin H.m) {
          H.m.[(s, (j, oget V.acts.[j]))] <- oget V.cs.[j];
        }
      }
      V.cl <- j :: V.cl;
    }
    return s;
  }

  proc fin(j : int, a : action) : unit = {
    var s, r;
    if (!V.fdone) {
      V.fdone <- true;
      if (j \in V.cl) {
        s <@ G.get(j);
        r <@ HI.o((s, (j, a)));
        V.win <- V.acts.[j] <> Some a /\ (j, r) \in V.coms;
      }
    }
  }
}.

module D0 (B : Adv) (G : RO) = {
  proc distinguish(u : unit) : bool = {
    H.init();
    Log(H).init();
    V.acts <- empty; V.cs <- empty; V.cl <- []; V.coms <- [];
    V.flag1 <- false; V.win <- false; V.fdone <- false;
    HI.bad2 <- false; HI.cnt <- 0;
    B(O0(G)).run();
    return V.win;
  }
}.

module DA (B : Adv) (G : RO) = {
  proc distinguish(u : unit) : bool = {
    H.init();
    Log(HI).init();
    V.acts <- empty; V.cs <- empty; V.cl <- []; V.coms <- [];
    V.flag1 <- false; V.win <- false; V.fdone <- false;
    HI.bad2 <- false; HI.cnt <- 0;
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

(* Some logged query carries the secret of an attempt that is sampled and still open. *)
op touched (sm : (int, secret) fmap) (cl : int list) (qs : input list) =
  has (fun (x : input) => exists j, j \in sm /\ !(j \in cl) /\ x.`1 = oget sm.[j]) qs.

op openown (sm : (int, secret) fmap) (acts : (int, action) fmap) (cl : int list) (x : input) =
  x.`2.`1 \in acts /\ !(x.`2.`1 \in cl) /\ x.`2.`1 \in sm /\
  x = (oget sm.[x.`2.`1], (x.`2.`1, oget acts.[x.`2.`1])).

lemma openown_touched (sm : (int, secret) fmap) acts cl (x : input) qs :
  openown sm acts cl x => touched sm cl (x :: qs).
proof.
rewrite /openown /touched /= => -[Ha [Hc [Hs Hx]]]; left.
by exists x.`2.`1; rewrite Hs Hc /=; rewrite {1}Hx.
qed.

lemma touched_cons (sm : (int, secret) fmap) cl (x : input) qs :
  touched sm cl qs => touched sm cl (x :: qs).
proof. by rewrite /touched /= => ->. qed.

lemma openown_upd (sm : (int, secret) fmap) acts cl (j : int) (s : secret) (a : action) (x : input) :
  !(j \in cl) =>
  openown sm.[j <- s] acts.[j <- a] cl x = (if x.`2.`1 = j then x = (s, (j, a)) else openown sm acts cl x).
proof. by rewrite /openown => Hj; case: (x.`2.`1 = j) => Hx; smt(get_setE mem_set). qed.

lemma touched_grow (sm : (int, secret) fmap) cl (qs : input list) (j : int) (s : secret) :
  touched sm cl qs => j \notin sm => touched sm.[j <- s] cl qs.
proof.
rewrite /touched !hasP => -[x [Hx [i [Hi [Hc Hs]]]]] Hj; exists x; split => //.
by exists i; rewrite mem_set Hi /= get_setE; smt().
qed.

lemma openown_close (sm : (int, secret) fmap) acts cl (j : int) (x : input) :
  openown sm acts (j :: cl) x = (openown sm acts cl x /\ x.`2.`1 <> j).
proof. by rewrite /openown /=; smt(). qed.

lemma touched_close (sm : (int, secret) fmap) cl (qs : input list) (j : int) :
  touched sm cl qs => j \in sm => !(oget sm.[j] \in map fst qs) => touched sm (j :: cl) qs.
proof.
rewrite /touched !hasP => -[x [Hx [i [Hi [Hc Hs]]]]] Hj Hn; exists x; split => //.
exists i; rewrite Hi /=; split; last done.
case: (i = j) => // Hij; apply Hn; rewrite -Hij -Hs; exact (map_f fst).
qed.

lemma openown_set_closed (sm : (int, secret) fmap) acts cl (j : int) (s : secret) (x : input) :
  j \in cl => openown sm.[j <- s] acts cl x = openown sm acts cl x.
proof. by rewrite /openown get_setE mem_set; smt(). qed.

lemma openown_closed (sm : (int, secret) fmap) acts cl (x : input) :
  x.`2.`1 \in cl => !openown sm acts cl x.
proof. by rewrite /openown => ->. qed.

(* DA run on lazily sampled secrets, written out flat so that the failure-event tactic can see the adversary call. *)
(* OA on lazily sampled secrets, with the reveal reading the secret drawn at close. *)
module OB : AO = {
  include OA(LRO) [-fin]

  proc fin(j : int, a : action) : unit = {
    var s, r;
    if (!V.fdone) {
      V.fdone <- true;
      if (j \in V.cl) {
        s <- oget RO.m.[j];
        r <@ HI.o((s, (j, a)));
        V.win <- V.acts.[j] <> Some a /\ (j, r) \in V.coms;
      }
    }
  }
}.

module GB (B : Adv) = {
  proc main() : bool = {
    LRO.init();
    H.init();
    Log(HI).init();
    V.acts <- empty; V.cs <- empty; V.cl <- []; V.coms <- [];
    V.flag1 <- false; V.win <- false; V.fdone <- false;
    HI.bad2 <- false; HI.cnt <- 0;
    B(OB).run();
    return V.win;
  }
}.

section.

declare module B <: Adv {-RO, -LRO, -FRO, -H, -HI, -Log, -V}.

declare axiom B_ll (O <: AO {-B}) :
  islossless O.o => islossless O.own => islossless O.put => islossless O.close => islossless O.fin =>
  islossless B(O).run.

lemma G0_GA :
  equiv [MainD(D0(B), RO).distinguish ~ MainD(DA(B), RO).distinguish :
         ={glob B, arg} ==> !(V.flag1{2} \/ touched RO.m{2} V.cl{2} Log.qs{2}) => ={res}].
proof.
proc; inline D0(B, RO).distinguish DA(B, RO).distinguish.
wp.
call (_: V.flag1 \/ touched RO.m V.cl Log.qs,
         ={Log.qs, V.acts, V.cs, V.cl, V.coms, V.win, V.fdone, RO.m} /\
         (forall (j : int), j \in V.acts{2} => j \in RO.m{2} /\ j \in V.cs{2} /\ 0 <= j < P) /\
         (forall (x : input), H.m{1}.[x] =
            if openown RO.m{2} V.acts{2} V.cl{2} x then V.cs{2}.[x.`2.`1] else H.m{2}.[x]) /\
         (forall (x : input), x \in H.m{2} => x \in Log.qs{2} \/ x.`2.`1 \in V.cl{2}) /\
         (forall (j : int), j \in RO.m{2} => j \in V.acts{2} \/ j \in V.cl{2})).
+ exact B_ll.
(* o *)
+ proc; inline *; sp; if => //; auto => />.
  move=> &1 &2 Hnb Hacts Hm Hr2 Hsm _ r _.
  have Hown : !touched RO.m{2} V.cl{2} (x{2} :: Log.qs{2}) => !openown RO.m{2} V.acts{2} V.cl{2} x{2}.
  + by apply contra => Ho; exact (openown_touched _ _ _ _ (Log.qs{2}) Ho).
  have Heq : !touched RO.m{2} V.cl{2} (x{2} :: Log.qs{2}) => H.m{1}.[x{2}] = H.m{2}.[x{2}].
  + by move=> Ht; rewrite Hm (Hown Ht).
  smt(get_setE domE).
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(ddig_ll).
+ by move=> _; proc; inline *; sp; if; auto => />; smt(ddig_ll).
(* own *)
+ proc; inline *; sp; if => //.
  wp; rnd; wp; rnd; auto => />.
  move=> &1 &2 Hnb Hacts Hm Hr2 Hsm Hj0 Hj1 Hja Hjc rL _.
  have Hfr : j{2} \notin RO.m{2} by smt().
  split; last by smt().
  move=> _ r _; rewrite get_set_sameE /=.
  have Hup : forall (x : input), openown RO.m{2}.[j{2} <- rL] V.acts{2}.[j{2} <- a{2}] V.cl{2} x =
    (if x.`2.`1 = j{2} then x = (rL, (j{2}, a{2})) else openown RO.m{2} V.acts{2} V.cl{2} x).
  + by move=> x; apply openown_upd.
  split.
  + move=> Hx0 Ht; rewrite get_set_sameE /=.
    split; first smt(get_setE mem_set).
    split; last smt(mem_set).
    move=> x; rewrite Hup get_setE; case: (x.`2.`1 = j{2}) => Hxj.
    + case: (x = (rL, (j{2}, a{2}))) => Hx; first by rewrite Hx /= get_set_sameE.
      by rewrite Hm /openown; smt().
    have Hne : x <> (rL, (j{2}, a{2})) by smt().
    by rewrite Hne /= Hm get_setE Hxj.
  move=> Hin Ht.
  have Hm2 : (rL, (j{2}, a{2})) \in H.m{2}.
  + have Ho : !openown RO.m{2} V.acts{2} V.cl{2} (rL, (j{2}, a{2})) by rewrite /openown /= Hja.
    by move: Hin; rewrite !domE Hm Ho /=.
  have [Hq | Hc] := Hr2 _ Hm2; last by smt().
  have : touched RO.m{2}.[j{2} <- rL] V.cl{2} Log.qs{2}.
  + rewrite /touched hasP; exists (rL, (j{2}, a{2})); split => //=.
    by exists j{2}; rewrite mem_set get_set_sameE.
  smt().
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
  move=> &1 &2 Hnb Hacts Hm Hr2 Hsm Hj0 Hj1 Hjc r _.
  have Hoc : forall (sm : (int, secret) fmap) (x : input),
    openown sm V.acts{2} (j{2} :: V.cl{2}) x = (openown sm V.acts{2} V.cl{2} x /\ x.`2.`1 <> j{2}).
  + by move=> sm x; apply openown_close.
  have Hos : forall (x : input), x.`2.`1 <> j{2} =>
    openown RO.m{2}.[j{2} <- r] V.acts{2} V.cl{2} x = openown RO.m{2} V.acts{2} V.cl{2} x.
  + by move=> x Hx; rewrite /openown get_setE mem_set; smt().
  split.
  + move=> Hjm _; have Hja : j{2} \notin V.acts{2} by smt().
    split; first by move=> Hj; smt().
    move=> _ _.
    split; first smt(mem_set).
    split.
    + move=> x; rewrite Hoc; case: (x.`2.`1 = j{2}) => Hx.
      + by rewrite Hx /= Hm /openown; smt().
      by rewrite (Hos x Hx) /=; apply Hm.
    split; first smt().
    smt(mem_set).
  move=> Hjm Hnq; split; last by move=> Hja; smt().
  move=> Hja; split.
  + move=> Hx0 _.
    split.
    + move=> x; rewrite Hoc get_setE.
      case: (x = (oget RO.m{2}.[j{2}], (j{2}, oget V.acts{2}.[j{2}]))) => Hx.
      + rewrite Hx /=; have := Hm (oget RO.m{2}.[j{2}], (j{2}, oget V.acts{2}.[j{2}])).
        rewrite /openown /=; smt().
      have := Hm x; rewrite /openown; smt().
    split; first smt(mem_set).
    smt().
  move=> Hx0; have [Hq | Hc] := Hr2 _ Hx0; last smt().
  have := map_f fst _ _ Hq; smt().
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(dsecret_ll).
+ move=> _; proc; inline *; sp; if; auto => />.
  move=> &hr Hb _ _ _; split; first exact dsecret_ll.
  move=> _ v _ _; split.
  + move=> Hj; case: (oget RO.m{hr}.[j{hr} <- v].[j{hr}] \in map fst Log.qs{hr}) => // Hn.
    case: Hb => [-> // | Ht]; right.
    by apply touched_close; [exact touched_grow | rewrite mem_set | done].
  move=> Hj; case: (oget RO.m{hr}.[j{hr}] \in map fst Log.qs{hr}) => // Hn.
  by case: Hb => [-> // | Ht]; right; apply touched_close.
(* fin *)
+ proc; inline *; sp; if => //; sp; if => //; auto => />.
  move=> &1 &2 fd Hnb Hacts Hm Hr2 Hsm Hfd Hjc r0 _.
  have Hcl : forall (sm : (int, secret) fmap) (x : input), x.`2.`1 = j{2} => !openown sm V.acts{2} V.cl{2} x.
  + by move=> sm x Hx; apply openown_closed; rewrite Hx.
  have Hset : forall (x : input), openown RO.m{2}.[j{2} <- r0] V.acts{2} V.cl{2} x = openown RO.m{2} V.acts{2} V.cl{2} x.
  + by move=> x; apply openown_set_closed.
  have Hpt : forall (s : secret) (a : action), H.m{1}.[(s, (j{2}, a))] = H.m{2}.[(s, (j{2}, a))].
  + by move=> s a; rewrite Hm Hcl.
  have Hm' : forall (x : input), H.m{1}.[x] = if openown RO.m{2}.[j{2} <- r0] V.acts{2} V.cl{2} x then V.cs{2}.[x.`2.`1] else H.m{2}.[x].
  + by move=> x; rewrite Hset Hm.
  split; move=> Hjm r _.
  + have Hp := Hpt r0 a{2}; rewrite get_set_sameE /=.
    split => Hn2; split => Hn1 Ht.
    + split; first smt(get_set_sameE).
      split; first smt(mem_set).
      split.
      + move=> x; rewrite Hset !get_setE; case: (x = (r0, (j{2}, a{2}))) => Hx.
        + by rewrite Hx /= (Hcl RO.m{2} (r0, (j{2}, a{2}))).
        by apply Hm.
      smt(mem_set).
    + smt(domE).
    + smt(domE).
    rewrite Hp /=; split; first smt(mem_set).
    split; first done.
    smt(mem_set).
  have Hp := Hpt (oget RO.m{2}.[j{2}]) a{2}.
  split => Hn2; split => Hn1.
  + split; first smt(get_set_sameE).
    split.
    + move=> x; rewrite !get_setE; case: (x = (oget RO.m{2}.[j{2}], (j{2}, a{2}))) => Hx.
      + by rewrite Hx /= (Hcl RO.m{2} (oget RO.m{2}.[j{2}], (j{2}, a{2}))).
      by apply Hm.
    smt(mem_set).
  + smt(domE).
  + smt(domE).
  by rewrite Hp.
+ by move=> &2 _; proc; inline *; sp; if; [sp; if; auto; smt(dsecret_ll ddig_ll) | auto].
+ move=> _; proc; inline *; sp; if; last by auto.
  sp; if; last by auto.
  auto => /> &2 fd Hb _ _; split; first exact dsecret_ll.
  move=> _ v _ _; split; last by move=> _; exact ddig_ll.
  move=> Hj; split; first exact ddig_ll.
  move=> _ c _ _; case: Hb => [-> // | Ht]; right; exact touched_grow.
inline *; auto => />.
split; first smt(mem_empty emptyE).
by move=> rL rR BL mL qsL aL clL cmL csL fdL wL smL BR mR qsR aR clR cmR csR fdR f1R wR smR /#.
qed.


lemma GA_GB &m :
  Pr[MainD(DA(B), RO).distinguish() @ &m : V.flag1 \/ HI.bad2] =
  Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1 \/ HI.bad2].
proof.
byequiv (FullEager.RO_LRO (DA(B)) _) => //; last by move=> _; exact dsecret_ll.
qed.

lemma GB_cl : hoare [MainD(DA(B), LRO).distinguish :
  true ==> uniq V.cl /\ forall (i : int), i \in V.cl => 0 <= i < P].
proof.
proc; inline DA(B, LRO).distinguish; wp.
call (_: uniq V.cl /\ forall (i : int), i \in V.cl => 0 <= i < P).
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; sp; if; auto.
+ by proc; auto.
+ by proc; inline *; sp; if; auto => />; smt().
+ by proc; inline *; sp; if; [sp; if; auto | auto].
by inline *; auto.
qed.

lemma DA_GB : equiv [MainD(DA(B), LRO).distinguish ~ GB(B).main :
  ={glob B} ==> ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt}].
proof.
proc; inline *; wp.
call (_: ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt} /\ (forall (i : int), i \in V.cl{2} => i \in RO.m{2})).
+ by proc; inline *; sp; if => //; auto.
+ by proc; inline *; sp; if => //; auto.
+ by proc; auto.
+ proc; inline *; sp; if => //; auto => />; smt(mem_set).
+ proc; inline *; sp; if => //; sp; if => //; wp; rnd; wp; rnd{1}; auto => />; smt(dsecret_ll).
by auto; smt(mem_empty).
qed.

lemma GB_flag1 &m :
  Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1] <= P%r * (q%r * eps_s).
proof.
have -> : Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1] =
          Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1 /\ size V.cl <= P].
+ byequiv (_: ={glob B, arg} ==> ={V.flag1, V.cl} /\ uniq V.cl{2} /\ forall (i : int), i \in V.cl{2} => 0 <= i < P) => //.
  + by conseq (_: _ ==> ={V.flag1, V.cl}) _ GB_cl => //; sim.
  move=> &1 &2 [[Hf Hc] [Hu Hr]].
  have := uniq_leq_size V.cl{2} (iota_ 0 P) Hu _; first by move=> i /Hr; rewrite mem_iota.
  rewrite size_iota; smt(P_ge0).
have -> : Pr[MainD(DA(B), LRO).distinguish() @ &m : V.flag1 /\ size V.cl <= P] =
          Pr[GB(B).main() @ &m : V.flag1 /\ size V.cl <= P].
+ by byequiv DA_GB.
fel 12 (size V.cl) (fun _ => q%r * eps_s) P V.flag1
    [OB.close : (0 <= j < P /\ !(j \in V.cl)); Log(HI).o : false]
    ((forall (i : int), i \in RO.m => i \in V.cl) /\ size Log.qs <= q) => //.
+ rewrite Bigreal.sumri_const; first exact P_ge0.
  done.
+ inline *; auto.
  by move=> &hr _; rewrite q_ge0 /=; move=> i; rewrite mem_empty.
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


lemma GB_cnt : hoare [GB(B).main : true ==> HI.cnt <= q + 1].
proof.
proc.
call (_: HI.cnt <= size Log.qs + b2i V.fdone /\ size Log.qs <= q).
+ by proc; inline *; sp; if; auto; smt(size_ge0).
+ by proc; inline *; sp; if; auto.
+ by proc; auto.
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; sp; if; [sp; if; auto; smt() | auto].
inline *; auto => />; smt(q_ge0).
qed.

lemma GB_bad2 &m :
  Pr[GB(B).main() @ &m : HI.bad2] <= (q + 1)%r * (K%r * eps_d).
proof.
have -> : Pr[GB(B).main() @ &m : HI.bad2] = Pr[GB(B).main() @ &m : HI.bad2 /\ HI.cnt <= q + 1].
+ by byequiv (_: ={glob B} ==> ={HI.bad2, HI.cnt} /\ HI.cnt{2} <= q + 1) => //; conseq (_: _ ==> ={HI.bad2, HI.cnt}) _ GB_cnt => //; sim.
fel 12 HI.cnt (fun _ => K%r * eps_d) (q + 1) HI.bad2
    [HI.o : true; OB.put : false]
    (size V.coms <= K) => //.
+ by rewrite Bigreal.sumri_const; [smt(q_ge0) | done].
+ by inline *; auto => />; smt(K_ge0).
+ proc; wp; rnd (fun r => (x.`2.`1, r) \in V.coms).
  + skip => &hr Hpre /=.
    split.
    + have Hle := mu_le ddig (fun r => (x{hr}.`2.`1, r) \in V.coms{hr}) (mem (map snd V.coms{hr})) _.
      + by move=> r _ /= Hr; apply (map_f snd _ _ Hr).
      have := mu_mem_le_mu1 ddig (map snd V.coms{hr}) eps_d ddig_le.
      rewrite size_map => Hm; apply (ler_trans _ _ _ Hle); apply (ler_trans _ _ _ Hm).
      by apply ler_wpmul2r; [exact eps_d_ge0 | smt()].
    smt().
  by move=> _; smt(K_ge0 eps_d_ge0).
+ by move=> c; proc; auto => /> &hr; smt().
+ by bypr => &hr; split => //; smt(K_ge0 eps_d_ge0).
by move=> b c; proc; auto; smt(size_ge0).
qed.


lemma GA_win : hoare [MainD(DA(B), RO).distinguish : true ==> V.win => V.flag1 \/ HI.bad2].
proof.
proc; inline DA(B, RO).distinguish; wp.
call (_: (forall (i : int), i \in V.cl => i \in RO.m) /\
         (forall (x : input), x \in H.m => x \in Log.qs \/ x.`2.`1 \in V.cl) /\
         (forall (x : input), x \in H.m => x.`2.`1 \in V.cl => x.`1 = oget RO.m.[x.`2.`1] =>
             V.acts.[x.`2.`1] <> Some x.`2.`2 => (x.`2.`1, oget H.m.[x]) \in V.coms => V.flag1 \/ HI.bad2) /\
         (V.win => V.flag1 \/ HI.bad2)).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set).
+ proc; auto => />; smt().
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set map_f).
+ proc; inline *; sp; if; [sp; if; auto => />; smt(get_setE mem_set) | auto].
by inline *; auto => />; smt(mem_empty).
qed.


lemma GA_bound &m :
  Pr[MainD(DA(B), RO).distinguish() @ &m : V.flag1 \/ HI.bad2]
  <= P%r * (q%r * eps_s) + (q + 1)%r * (K%r * eps_d).
proof.
rewrite (GA_GB &m).
rewrite Pr[mu_or].
have Hb : Pr[MainD(DA(B), LRO).distinguish() @ &m : HI.bad2] = Pr[GB(B).main() @ &m : HI.bad2].
+ by byequiv DA_GB.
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
  islossless O.o => islossless O.own => islossless O.put => islossless O.close => islossless O.fin =>
  islossless B(O).run.

local lemma W_ll (O <: AO {-B}) :
  islossless O.o => islossless O.own => islossless O.put => islossless O.close => islossless O.fin =>
  islossless W(B, O).run.
proof.
move=> Ho Hw Hp Hc Hf; proc.
while (true) (P - i); first by move=> z; wp; call Hc; auto => /#.
by wp; call (B_ll O Ho Hw Hp Hc Hf); auto => /#.
qed.

local lemma D0_W &m :
  Pr[MainD(D0(B), RO).distinguish() @ &m : res] = Pr[MainD(D0(W(B)), RO).distinguish() @ &m : res].
proof.
byequiv => //; proc; inline D0(B, RO).distinguish D0(W(B), RO).distinguish W(B, O0(RO)).run; wp.
while{2} (V.win{1} = V.win{2}) (P - i{2}).
+ move=> &1 z; wp; inline *; sp; if; auto; smt(dsecret_ll).
wp; call (_: ={RO.m, H.m, Log.qs, glob V, HI.bad2, HI.cnt}); try by sim.
by inline *; auto => /#.
qed.

local lemma GA_W : hoare [MainD(DA(W(B)), RO).distinguish :
  true ==> !touched RO.m V.cl Log.qs /\ res = V.win].
proof.
proc; inline DA(W(B), RO).distinguish W(B, OA(RO)).run; wp.
while ((forall (j : int), j \in RO.m => 0 <= j < P) /\ (forall (j : int), j \in V.cl => 0 <= j < P) /\
       0 <= i /\ forall (k : int), 0 <= k < i => k \in V.cl).
+ inline *; sp; if; auto => />; smt(mem_set).
wp; call (_: (forall (j : int), j \in RO.m => 0 <= j < P) /\ (forall (j : int), j \in V.cl => 0 <= j < P)).
+ by proc; inline *; sp; if; auto.
+ proc; inline *; sp; if; auto => />; smt(mem_set).
+ by proc; auto.
+ proc; inline *; sp; if; auto => />; smt(mem_set).
+ proc; inline *; sp; if; [sp; if; auto => />; smt(mem_set) | auto].
inline *; auto; split; first smt(mem_empty).
move=> _ qs cl m [Hm Hc]; split; first smt().
move=> cl0 m0 i0 Hi [Hm0 [Hc0 [Hi0 Hk]]]; rewrite /touched hasPn => x _ /=; smt().
qed.

lemma win_bound &m :
  Pr[MainD(D0(B), RO).distinguish() @ &m : res]
  <= P%r * (q%r * eps_s) + (q + 1)%r * (K%r * eps_d).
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
