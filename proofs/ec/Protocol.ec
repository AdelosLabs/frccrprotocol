require import AllCore List FMap Distr DList StdOrder IntDiv PROM.
require Key Exposure Merkle.

type key, secret, action, digest.

op dkey  : key distr.
op dsec  : secret distr.
op ddig  : digest distr.
op eps_k : real.
op eps_s : real.
op eps_d : real.
op U     : int.
op C     : int.
op D     : int.
op qk    : int.
op qh    : int.
op qm    : int.
op Kc    : int.
op Rv    : int.
op acct  : int -> int.

axiom dkey_ll : is_lossless dkey.
axiom dsec_ll : is_lossless dsec.
axiom ddig_ll : is_lossless ddig.
axiom dkey_le : forall x, mu1 dkey x <= eps_k.
axiom dsec_le : forall x, mu1 dsec x <= eps_s.
axiom ddig_le : forall x, mu1 ddig x <= eps_d.
axiom U_ge0   : 0 <= U.
axiom C_ge0   : 0 <= C.
axiom D_ge0   : 0 <= D.
axiom qk_ge0  : 0 <= qk.
axiom qh_ge0  : 0 <= qh.
axiom qm_ge0  : 0 <= qm.
axiom Kc_ge0  : 0 <= Kc.
axiom Rv_ge0  : 0 <= Rv.

op W : int = 2 ^ D.
op P : int = C * W.

lemma W_gt0 : 0 < W by rewrite /W; apply StdOrder.IntOrder.expr_gt0.
lemma P_ge0 : 0 <= P by rewrite /P; smt(C_ge0 W_gt0).

clone Key as KY with
  type key <- key, type digest <- secret, type bits <- unit,
  op dkey <- dkey, op ddig <- dsec, op eps_k <- eps_k, op q <- qk, op U <- U
proof *.
realize dkey_ll by exact dkey_ll.
realize ddig_ll by exact dsec_ll.
realize dkey_le by exact dkey_le.
realize q_ge0 by exact qk_ge0.
realize U_ge0 by exact U_ge0.

clone Exposure as EX with
  type secret <- secret, type action <- action, type digest <- digest,
  op dsecret <- dsec, op ddig <- ddig, op eps_s <- eps_s, op eps_d <- eps_d, op q <- qh, op P <- P, op K <- Kc, op R <- Rv
proof *.
realize dsecret_ll by exact dsec_ll.
realize ddig_ll by exact ddig_ll.
realize dsecret_le by exact dsec_le.
realize ddig_le by exact ddig_le.
realize q_ge0 by exact qh_ge0.
realize P_ge0 by exact P_ge0.
realize K_ge0 by exact Kc_ge0.
realize R_ge0 by exact Rv_ge0.

clone Merkle as MK with
  type data <- int * digest, type digest <- digest,
  op ddig <- ddig, op eps_d <- eps_d, op q <- qm + C * (2 * W - 1) + Rv * (D + 1), op D <- D
proof *.
realize ddig_ll by exact ddig_ll.
realize ddig_le by exact ddig_le.
realize q_ge0 by smt(qm_ge0 C_ge0 W_gt0 Rv_ge0 D_ge0).
realize D_ge0 by exact D_ge0.

axiom acct_rng : forall (n : int), 0 <= n < P => 0 <= acct n < U.

(* The tree of cell c, read off the build table, and its leaf data. *)
op Tc (T : (int * int * int, digest) fmap) (c : int) : int * int -> digest =
  fun (kj : int * int) => oget T.[(c, kj.`1, kj.`2)].

op datc (hs : (int, digest) fmap) (c : int) : int -> int * digest =
  fun (i : int) => (c * W + i, oget hs.[c * W + i]).

(* The head and commitment layer, as Exposure.ec's AO with the leaf head passed to the reveal. *)
module type EL = {
  proc o(x : EX.input) : digest
  proc hd(j : int) : digest
  proc own(j : int, a : action) : digest
  proc put(j : int, c : digest) : unit
  proc close(j : int) : secret
  proc fin(j : int, a : action, s : secret, h : digest) : unit
}.

(* The adversary's view of the protocol. *)
module type PO = {
  proc hk(x : KY.input) : secret
  proc label(u : int) : secret
  proc ho(x : EX.input) : digest
  proc mo(x : MK.input) : digest
  proc hd(n : int) : digest
  proc root(c : int) : digest
  proc own(n : int, a : action) : digest
  proc put(n : int, c : digest) : unit
  proc close(n : int) : secret
  proc fin(n : int, a : action, s : secret, h : digest, p : MK.path) : unit
}.

module type PAdv (O : PO) = {
  proc run() : unit
}.

(* Shared protocol state: Merkle queries of the adversary, the build table, the heads, the reveals checked so far. *)
module ST = {
  var mq    : int
  var tb    : (int * int * int, digest) fmap
  var hs    : (int, digest) fmap
  var nf    : int
}.

(* The head and commitment layer with secrets from a keyed function: the honest wallet of the protocol. *)
module SE (K : KY.KOracle) : EL = {
  var hm   : (EX.input, digest) fmap
  var qs   : EX.input list
  var own  : (int * EX.tag, digest) fmap
  var cl   : int list
  var coms : (int * digest) list
  var win  : bool
  var winx : bool

  proc init() : unit = {
    hm <- empty; qs <- []; own <- empty; cl <- []; coms <- []; win <- false; winx <- false;
  }

  proc hc(x : EX.input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin hm) { hm.[x] <- r; }
    return oget hm.[x];
  }

  proc reg() : unit = {
    var i, s, h;
    i <- 0;
    while (i < P) {
      s <@ K.secret(acct i, i);
      h <@ hc((s, (i, EX.Hd)));
      own.[(i, EX.Hd)] <- h;
      i <- i + 1;
    }
  }

  proc o(x : EX.input) : digest = {
    var r;
    r <- witness;
    if (size qs < qh) {
      qs <- x :: qs;
      r <@ hc(x);
    }
    return r;
  }

  proc hd(j : int) : digest = {
    return oget own.[(j, EX.Hd)];
  }

  proc own(j : int, a : action) : digest = {
    var s, c;
    c <- witness;
    if (0 <= j < P /\ (j, EX.Ac a) \notin own /\ !(j \in cl)) {
      s <@ K.secret(acct j, j);
      c <@ hc((s, (j, EX.Ac a)));
      own.[(j, EX.Ac a)] <- c;
    }
    return c;
  }

  proc put(j : int, c : digest) : unit = {
    if (0 <= j < P /\ !(j \in cl) /\ size coms < Kc) { coms <- (j, c) :: coms; }
  }

  proc close(j : int) : secret = {
    var s;
    s <- witness;
    if (0 <= j < P /\ !(j \in cl)) {
      s <@ K.secret(acct j, j);
      cl <- j :: cl;
    }
    return s;
  }

  (* win is the protocol's acceptance (the reveal's head h); winx is Exposure.ec's (the honest head). *)
  proc fin(j : int, a : action, s : secret, h : digest) : unit = {
    var hv, r;
    if (j \in cl) {
      hv <@ hc((s, (j, EX.Hd)));
      r <@ hc((s, (j, EX.Ac a)));
      win <- win \/ (hv = h /\ (j, EX.Ac a) \notin own /\ (j, r) \in coms);
      winx <- winx \/ (own.[(j, EX.Hd)] = Some hv /\ (j, EX.Ac a) \notin own /\ (j, r) \in coms);
    }
  }
}.

(* The Merkle hash, lazily sampled. *)
module SM : MK.Oracle = {
  var mm : (MK.input, digest) fmap

  proc init() : unit = { mm <- empty; }

  proc o(x : MK.input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin mm) { mm.[x] <- r; }
    return oget mm.[x];
  }
}.

module PO (HK : KY.Oracle) (K : KY.KOracle) (E : EL) (M : MK.Oracle) : PO = {
  proc hk(x : KY.input) : secret = { var r; r <@ HK.o(x); return r; }
  proc label(u : int) : secret = { var r; r <@ K.label(u); return r; }
  proc ho(x : EX.input) : digest = { var r; r <@ E.o(x); return r; }

  proc mo(x : MK.input) : digest = {
    var r;
    r <- witness;
    if (ST.mq < qm) {
      ST.mq <- ST.mq + 1;
      r <@ M.o(x);
    }
    return r;
  }

  proc hd(n : int) : digest = { var r; r <@ E.hd(n); return r; }
  proc root(c : int) : digest = { return oget ST.tb.[(c, D, 0)]; }
  proc own(n : int, a : action) : digest = { var r; r <@ E.own(n, a); return r; }
  proc put(n : int, c : digest) : unit = { E.put(n, c); }
  proc close(n : int) : secret = { var r; r <@ E.close(n); return r; }

  proc walk(d : int * digest, p : MK.path) : digest = {
    var c;
    c <@ M.o(MK.Lf d);
    while (p <> []) {
      c <@ M.o(MK.step c (head witness p));
      p <- behead p;
    }
    return c;
  }

  (* The verifier: the leaf (n, h) must climb, with the position's bits, to the root of n's cell; then the head
     and commitment checks of the layer below. Up to Rv reveals are checked, for any accounts, and the adversary
     wins if any of them is accepted. *)
  proc fin(n : int, a : action, s : secret, h : digest, p : MK.path) : unit = {
    var r;
    if (ST.nf < Rv) {
      ST.nf <- ST.nf + 1;
      if (0 <= n < P /\ map fst p = MK.bits (n %% W)) {
        r <@ walk((n, h), p);
        if (r = oget ST.tb.[(n %/ W, D, 0)]) { E.fin(n, a, s, h); }
      }
    }
  }
}.

(* Registration has happened in the layer below; this builds every cell's tree and runs the adversary. *)
module PG (A : PAdv) (HK : KY.Oracle) (K : KY.KOracle) (E : EL) (M : MK.Oracle) = {
  proc build() : unit = {
    var n, c, k, j, v;
    n <- 0;
    while (n < P) {
      v <@ E.hd(n);
      ST.hs.[n] <- v;
      n <- n + 1;
    }
    c <- 0;
    while (c < C) {
      k <- 0;
      while (k <= D) {
        j <- 0;
        while (j < 2 ^ (D - k)) {
          v <@ M.o(MK.tptT (Tc ST.tb c) (datc ST.hs c) k j);
          ST.tb.[(c, k, j)] <- v;
          j <- j + 1;
        }
        k <- k + 1;
      }
      c <- c + 1;
    }
  }

  proc main() : unit = {
    ST.mq <- 0; ST.tb <- empty; ST.hs <- empty; ST.nf <- 0;
    build();
    A(PO(HK, K, E, M)).run();
  }
}.

(* The protocol against Key.ec's oracles: KY.G0 (BK A) is the real experiment, KY.G1 (BK A) the one with
   independent secrets. *)
module BK (A : PAdv) (HK : KY.Oracle) (K : KY.KOracle) = {
  proc guess() : bool = {
    SE(K).init();
    SM.init();
    SE(K).reg();
    PG(A, HK, K, SE(K), SM).main();
    return SE.win;
  }
}.

(* The protocol against Exposure.ec's oracles. *)
module EAd (O : EX.AO) : EL = {
  proc o(x : EX.input) : digest = { var r; r <@ O.o(x); return r; }
  proc hd(j : int) : digest = { var r; r <@ O.hd(j); return r; }
  proc own(j : int, a : action) : digest = { var r; r <@ O.own(j, a); return r; }
  proc put(j : int, c : digest) : unit = { O.put(j, c); }
  proc close(j : int) : secret = { var r; r <@ O.close(j); return r; }
  proc fin(j : int, a : action, s : secret, h : digest) : unit = { O.fin(j, a, s); }
}.

module BE (A : PAdv) (O : EX.AO) = {
  proc run() : unit = {
    KY.RO.init();
    KY.R.init();
    KY.Log(KY.RO).init();
    KY.V.ks <$ dlist dkey U;
    SM.init();
    PG(A, KY.Log(KY.RO), KY.IdealK, EAd(O), SM).main();
  }
}.

(* The protocol against Merkle.ec's oracle. *)
module BM (A : PAdv) (O : MK.Oracle) = {
  proc run() : bool = {
    KY.RO.init();
    KY.R.init();
    KY.Log(KY.RO).init();
    KY.V.ks <$ dlist dkey U;
    SE(KY.IdealK).init();
    SE(KY.IdealK).reg();
    PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), O).main();
    return false;
  }
}.


(* Every node of every cell's tree is in the Merkle table with the value the build recorded. *)
op node (mm : (MK.input, digest) fmap) (tb : (int * int * int, digest) fmap) (hs : (int, digest) fmap) (c k j : int) =
  mm.[MK.tptT (Tc tb c) (datc hs c) k j] = Some (Tc tb c (k, j)).

op built (mm : (MK.input, digest) fmap) (tb : (int * int * int, digest) fmap) (hs : (int, digest) fmap) =
  forall (c k j : int), 0 <= c < C => 0 <= k <= D => 0 <= j < 2 ^ (D - k) => node mm tb hs c k j.

op grows (m m' : (MK.input, digest) fmap) = forall (x : MK.input), x \in m => m'.[x] = m.[x].

lemma built_grow mm mm' tb hs : built mm tb hs => grows mm mm' => built mm' tb hs.
proof.
rewrite /built /node /grows => Hb Hg c k j Hc Hk Hj.
by have := Hb c k j Hc Hk Hj; smt(domE).
qed.

lemma coll_grow (mm mm' : (MK.input, digest) fmap) : MK.coll mm => grows mm mm' => MK.coll mm'.
proof. by rewrite /coll /grows => -[x y [Hx [Hy [Hxy Hm]]]] Hg; exists x y; smt(domE). qed.

lemma tpt_upd (tb : (int * int * int, digest) fmap) hs (c k j : int) (v : digest) (c' k' j' : int) :
  !(c' = c /\ k' = k + 1) =>
  MK.tptT (Tc tb.[(c, k, j) <- v] c') (datc hs c') k' j' = MK.tptT (Tc tb c') (datc hs c') k' j'.
proof. by move=> H; rewrite /tptT /Tc /=; case: (k' = 0) => // Hk; rewrite !get_setE /#. qed.

lemma node_upd (mm mm' : (MK.input, digest) fmap) tb hs (c k j : int) (v : digest) (c' k' j' : int) :
  node mm tb hs c' k' j' => grows mm mm' => (c', k', j') <> (c, k, j) => !(c' = c /\ k' = k + 1) =>
  node mm' tb.[(c, k, j) <- v] hs c' k' j'.
proof.
rewrite /node => Hn Hg Hne Hk; rewrite tpt_upd // /Tc get_setE /=.
have -> /= : !(c' = c /\ k' = k /\ j' = j) by smt().
by rewrite Hg; [smt(domE) | exact Hn].
qed.

lemma node_new (mm : (MK.input, digest) fmap) tb hs (c k j : int) (v : digest) :
  mm.[MK.tptT (Tc tb c) (datc hs c) k j] = Some v => node mm tb.[(c, k, j) <- v] hs c k j.
proof. by rewrite /node tpt_upd 1:/# => ->; rewrite /Tc get_set_sameE. qed.

op heads (own : (int * EX.tag, digest) fmap) (hs : (int, digest) fmap) =
  forall (n : int), 0 <= n < P => own.[(n, EX.Hd)] = Some (oget hs.[n]).

lemma heads_ac own hs (j : int) (a : action) (c : digest) :
  heads own hs => heads own.[(j, EX.Ac a) <- c] hs.
proof. by rewrite /heads => H n Hn; rewrite get_setE /=; apply H. qed.

(* Lemma c in the protocol: a reveal whose leaf is not the honest head of its position, with a path of the
   position's bits that climbs to its cell's root, leaves a collision in the Merkle table. *)
lemma proto_dead (mm : (MK.input, digest) fmap) tb hs (n : int) (h : digest) (p : MK.path) :
  built mm tb hs => 0 <= n < P => map fst p = MK.bits (n %% W) => h <> oget hs.[n] =>
  MK.root (fun x => oget mm.[x]) (n, h) p = oget tb.[(n %/ W, D, 0)] =>
  (forall (x : MK.input), x \in MK.allpts (fun x => oget mm.[x]) (n, h) p => x \in mm) =>
  MK.coll mm.
proof.
move=> Hb Hn Hp Hh Hr Ha.
pose c := n %/ W; pose i := n %% W.
have HW := W_gt0.
have Hc : 0 <= c < C by rewrite /c; split; [smt(divz_ge0) | move=> _; rewrite ltz_divLR //; smt()].
have Hi : 0 <= i < 2 ^ D by rewrite /i -/W; smt(modz_ge0 ltz_pmod).
have Hd : datc hs c i = (n, oget hs.[n]) by rewrite /datc /c /i -divz_eq.
have Ht : MK.treeok (fun x => oget mm.[x]) (Tc tb c) (datc hs c).
+ by move=> k j Hk Hj /=; have := Hb c k j Hc Hk Hj; rewrite /node => ->.
have [x y [Hx [Hy [Hxy Hxy']]]] := MK.dead_cred (fun x => oget mm.[x]) (Tc tb c) (datc hs c) i (n, h) p Hi Ht Hp _ _.
+ by rewrite Hd /= Hh.
+ by rewrite Hr /Tc.
have [_ Hist] := MK.climb_tree (fun x => oget mm.[x]) (Tc tb c) (datc hs c) i Hi Ht.
have [k j [Hk [Hj Hyk]]] := Hist y Hy.
have Hym := Hb c k j Hc Hk Hj.
rewrite /node -Hyk in Hym.
have Hxm := Ha x Hx.
by exists x y; smt(domE).
qed.

section.

declare module A <: PAdv {-KY.RO, -KY.R, -KY.Log, -KY.V, -EX.S.RO, -EX.S.LRO, -EX.S.FRO, -EX.H, -EX.HI, -EX.Log,
                          -EX.V, -MK.RO, -MK.ROI, -MK.Log, -SE, -SM, -ST}.

declare axiom A_ll (O <: PO {-A}) :
  islossless O.hk => islossless O.label => islossless O.ho => islossless O.mo => islossless O.hd =>
  islossless O.root => islossless O.own => islossless O.put => islossless O.close => islossless O.fin =>
  islossless A(O).run.

lemma PG_ll (HK <: KY.Oracle {-A, -ST}) (K <: KY.KOracle {-A, -ST}) (E <: EL {-A, -ST}) (M <: MK.Oracle {-A, -ST}) :
  islossless HK.o => islossless K.label => islossless E.o => islossless E.hd => islossless E.own =>
  islossless E.put => islossless E.close => islossless E.fin => islossless M.o =>
  islossless PG(A, HK, K, E, M).main.
proof.
move=> Hk Hl Eo Eh Ew Ep Ec Ef Mo; proc.
call (A_ll (PO(HK, K, E, M)) _ _ _ _ _ _ _ _ _ _).
+ by proc; call Hk.
+ by proc; call Hl.
+ by proc; call Eo.
+ by proc; sp; if; [wp; call Mo; auto | auto].
+ by proc; call Eh.
+ by proc; auto.
+ by proc; call Ew.
+ by proc; call Ep.
+ by proc; call Ec.
+ proc; sp; if; last by auto.
  sp; if; last by auto.
  seq 1 : true => //.
  + inline PO(HK, K, E, M).walk; wp.
    while (true) (size p0); first by move=> z; wp; call Mo; auto => />; smt(size_behead size_ge0).
    by wp; call Mo; auto; smt(size_ge0 size_eq0).
  by if; [call Ef | auto].
inline PG(A, HK, K, E, M).build; wp.
while (true) (C - c).
+ move=> z; wp.
  while (true) (D + 1 - k).
  + move=> z'; wp.
    by while (true) (2 ^ (D - k) - j); [move=> z''; wp; call Mo; auto => /# | auto => /#].
  by auto => /#.
wp; while (true) (P - n); first by move=> z; wp; call Eh; auto => /#.
by auto => /#.
qed.

lemma SM_ll : islossless SM.o.
proof. by proc; auto; smt(ddig_ll). qed.

lemma BK_ll (O <: KY.Oracle {-BK(A)}) (K <: KY.KOracle {-BK(A)}) :
  islossless O.o => islossless K.label => islossless K.secret => islossless BK(A, O, K).guess.
proof.
move=> Ho Hl Hs; proc.
call (PG_ll O K (SE(K)) SM Ho Hl _ _ _ _ _ _ SM_ll).
+ by proc; sp; if; [inline *; auto; smt(ddig_ll) | auto].
+ by proc; auto.
+ by proc; sp; if; [inline SE(K).hc; auto; call Hs; auto; smt(ddig_ll) | auto].
+ by proc; auto.
+ by proc; sp; if; [wp; call Hs; auto | auto].
+ by proc; if; [inline *; auto; smt(ddig_ll) | auto].
inline SE(K).reg; wp.
while (true) (P - i); first by move=> z; inline SE(K).hc; wp; rnd; wp; call Hs; auto; smt(ddig_ll).
by inline *; auto => /#.
qed.

lemma BE_ll (O <: EX.AO {-BE(A)}) :
  islossless O.o => islossless O.hd => islossless O.own => islossless O.put => islossless O.close =>
  islossless O.fin => islossless BE(A, O).run.
proof.
move=> Ho Hh Hw Hp Hc Hf; proc.
call (PG_ll (KY.Log(KY.RO)) KY.IdealK (EAd(O)) SM _ _ _ _ _ _ _ _ SM_ll).
+ by proc; sp; if; [inline *; auto; smt(dsec_ll) | auto].
+ by proc; sp; if; [inline *; auto; smt(dsec_ll) | auto].
+ by proc; call Ho.
+ by proc; call Hh.
+ by proc; call Hw.
+ by proc; call Hp.
+ by proc; call Hc.
+ by proc; call Hf.
by inline *; auto; smt(dlist_ll dkey_ll).
qed.

(* Step 1, keys: the real experiment against the one with independent secrets (Key.ec). *)
lemma key_step &m :
  Pr[KY.G0(BK(A)).main() @ &m : res] <=
  Pr[KY.G1(BK(A)).main() @ &m : res] + (qk%r * U%r * eps_k + (U * U)%r * eps_k).
proof. have := KY.key_bound (BK(A)) BK_ll &m; smt(). qed.

(* The verifier's climb through the lazily sampled Merkle hash. *)
lemma walk_spec (d0 : int * digest) (p0 : MK.path) (m0 : (MK.input, digest) fmap) :
  hoare [PO(KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).walk :
           d = d0 /\ p = p0 /\ SM.mm = m0 ==>
           grows m0 SM.mm /\
           forall (h : MK.input -> digest), (forall (x : MK.input), x \in SM.mm => h x = oget SM.mm.[x]) =>
             res = MK.root h d0 p0 /\ forall (x : MK.input), x \in MK.allpts h d0 p0 => x \in SM.mm].
proof.
proc; inline SM.o.
while (grows m0 SM.mm /\
       forall (h : MK.input -> digest), (forall (x : MK.input), x \in SM.mm => h x = oget SM.mm.[x]) =>
         MK.root h d0 p0 = MK.climb h c p /\
         forall (x : MK.input), x \in MK.allpts h d0 p0 => x \in SM.mm \/ x \in MK.pts h c p).
+ auto => /> &hr Hg Hinv Hp r _.
  have [e p' Hep] : exists e p', p{hr} = e :: p'.
  + by move: Hp; case: (p{hr}) => // e p' _; exists e p'.
  move: Hinv; rewrite Hep /= => Hinv.
  split.
  + move=> Hfresh; split; first by move=> x Hx; rewrite get_setE; smt(domE).
    move=> h Hh.
    have Hh0 : forall x, x \in SM.mm{hr} => h x = oget SM.mm{hr}.[x].
    + move=> x Hx; rewrite (Hh x); first by rewrite mem_set Hx.
      by rewrite get_setE; smt().
    have [Hr Hpts] := Hinv h Hh0.
    have Hst : h (MK.step c{hr} e) = r.
    + by rewrite (Hh (MK.step c{hr} e)); [rewrite mem_set | rewrite get_set_sameE].
    rewrite get_set_sameE /= -Hst; split; first done.
    by move=> x Hx; rewrite mem_set; have := Hpts x Hx; smt().
  move=> Hin h Hh; have [Hr Hpts] := Hinv h Hh.
  have Hst : h (MK.step c{hr} e) = oget SM.mm{hr}.[MK.step c{hr} e] by apply Hh.
  rewrite -Hst; split; first done.
  by move=> x Hx; have := Hpts x Hx; smt().
auto => /> r _.
have Hend : forall (mm : (MK.input, digest) fmap) (c0 : digest), grows m0 mm =>
  (forall (h : MK.input -> digest), (forall (x : MK.input), x \in mm => h x = oget mm.[x]) =>
     MK.root h d0 p0 = c0 /\ forall (x : MK.input), x \in MK.allpts h d0 p0 => x \in mm) =>
  forall (h : MK.input -> digest), (forall (x : MK.input), x \in mm => h x = oget mm.[x]) =>
    c0 = MK.root h d0 p0 /\ forall (x : MK.input), x \in MK.allpts h d0 p0 => x \in mm.
+ by move=> mm c0 _ Hf h Hh; have [Hr Ha] := Hf h Hh; split; [rewrite Hr | exact Ha].
split.
+ move=> Hfresh; split; last exact Hend.
  split; first by move=> x Hx; rewrite get_setE; smt(domE).
  move=> h Hh.
  have Hl : h (MK.Lf d0) = r.
  + by rewrite (Hh (MK.Lf d0)); [rewrite mem_set | rewrite get_set_sameE].
  rewrite get_set_sameE /= -Hl; split; first by rewrite /MK.root.
  by move=> x; rewrite /MK.allpts /= => -[-> | Hx]; [left; rewrite mem_set | right].
move=> Hin; split; last exact Hend.
move=> h Hh; have Hl : h (MK.Lf d0) = oget m0.[MK.Lf d0] by apply Hh.
rewrite -Hl; split; first by rewrite /MK.root.
by move=> x; rewrite /MK.allpts /= => -[-> | Hx]; [left | right].
qed.

(* The honest build puts every node of every tree in the Merkle table. *)
lemma build_spec : hoare [PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).build :
  (forall (n : int), 0 <= n < P => (n, EX.Hd) \in SE.own) ==> built SM.mm ST.tb ST.hs /\ heads SE.own ST.hs].
proof.
proc; inline SE(KY.IdealK).hd SM.o.
while (0 <= c <= C /\ heads SE.own ST.hs /\
       forall (c' k' j' : int), 0 <= c' < c => 0 <= k' <= D => 0 <= j' < 2 ^ (D - k') => node SM.mm ST.tb ST.hs c' k' j').
+ wp.
  while (0 <= c < C /\ 0 <= k <= D + 1 /\ heads SE.own ST.hs /\
         (forall (c' k' j' : int), 0 <= c' < c => 0 <= k' <= D => 0 <= j' < 2 ^ (D - k') => node SM.mm ST.tb ST.hs c' k' j') /\
         (forall (k' j' : int), 0 <= k' < k => 0 <= j' < 2 ^ (D - k') => node SM.mm ST.tb ST.hs c k' j')).
  + wp.
    while (0 <= c < C /\ 0 <= k <= D /\ 0 <= j <= 2 ^ (D - k) /\ heads SE.own ST.hs /\
           (forall (c' k' j' : int), 0 <= c' < c => 0 <= k' <= D => 0 <= j' < 2 ^ (D - k') => node SM.mm ST.tb ST.hs c' k' j') /\
           (forall (k' j' : int), 0 <= k' < k => 0 <= j' < 2 ^ (D - k') => node SM.mm ST.tb ST.hs c k' j') /\
           (forall (j' : int), 0 <= j' < j => node SM.mm ST.tb ST.hs c k j')).
    + auto => /> &hr Hc0 HcC Hk0 HkD Hj0 _ Hh Hprev Hlev Hcur Hjl r _.
      pose x := MK.tptT (Tc ST.tb{hr} c{hr}) (datc ST.hs{hr} c{hr}) k{hr} j{hr}.
      have Hgen : forall (mm' : (MK.input, digest) fmap), grows SM.mm{hr} mm' => x \in mm' =>
         (forall (c' k' j' : int), 0 <= c' => c' < c{hr} => 0 <= k' => k' <= D => 0 <= j' => j' < 2 ^ (D - k') =>
            node mm' ST.tb{hr}.[(c{hr}, k{hr}, j{hr}) <- oget mm'.[x]] ST.hs{hr} c' k' j') /\
         (forall (k' j' : int), 0 <= k' => k' < k{hr} => 0 <= j' => j' < 2 ^ (D - k') =>
            node mm' ST.tb{hr}.[(c{hr}, k{hr}, j{hr}) <- oget mm'.[x]] ST.hs{hr} c{hr} k' j') /\
         (forall (j' : int), 0 <= j' => j' < j{hr} + 1 =>
            node mm' ST.tb{hr}.[(c{hr}, k{hr}, j{hr}) <- oget mm'.[x]] ST.hs{hr} c{hr} k{hr} j').
      + move=> mm' Hg Hx; split; [|split].
        + move=> c' k' j' Ha Hb Hc Hd He Hf.
          by apply (node_upd SM.mm{hr}); [apply Hprev; smt() | exact Hg | smt() | smt()].
        + move=> k' j' Ha Hb Hc Hd.
          by apply (node_upd SM.mm{hr}); [apply Hlev; smt() | exact Hg | smt() | smt()].
        move=> j' Ha Hb; case: (j' = j{hr}) => [-> | Hne].
        + by apply node_new; smt(domE).
        by apply (node_upd SM.mm{hr}); [apply Hcur; smt() | exact Hg | smt() | smt()].
      split.
      + move=> Hfr; split; first smt().
        apply (Hgen SM.mm{hr}.[x <- r]); last by rewrite mem_set.
        by move=> y Hy; rewrite get_setE; smt(domE).
      move=> Hin; split; first smt().
      by apply (Hgen SM.mm{hr}).
    auto => /> &hr Hc0 HcC Hk0 HkD Hh Hprev Hlev HkD'.
    split; first by split; [smt(StdOrder.IntOrder.expr_ge0) | smt()].
    move=> mm tb j1 Hj1 _ Hj1' Hp Hl Hc; split; first smt().
    move=> k' j' Ha Hb Hc' Hd; case: (k' = k{hr}) => Hkk; first by rewrite Hkk; apply Hc; smt().
    by apply Hl; smt().
  auto => /> &hr Hc0 HcC Hh Hprev HcC'.
  split; first smt(D_ge0).
  move=> mm tb k0 Hk0 _ Hk0' Hp Hl; split; first smt().
  move=> c' k' j' Ha Hb Hc Hd He Hf; case: (c' = c{hr}) => Hcc; first by rewrite Hcc; apply Hl; smt().
  by apply Hp; smt().
wp.
while (0 <= n <= P /\ (forall (n0 : int), 0 <= n0 < P => (n0, EX.Hd) \in SE.own) /\
       forall (n0 : int), 0 <= n0 < n => SE.own.[(n0, EX.Hd)] = Some (oget ST.hs.[n0])).
+ auto => /> &hr Hn0 _ Hin Hpre Hn; split; first smt().
  move=> n0 Ha Hb; rewrite get_setE; case: (n0 = n{hr}) => Hne /=; [rewrite Hne; smt(domE) | smt()].
wp; skip => &hr Hin; split; first smt(P_ge0).
move=> hs n0 Hn [[Hn0 HnP] [Hin' Hh]]; split.
+ split; first smt(C_ge0).
  by split; [move=> m Hm; apply Hh; smt() | smt()].
move=> mm tb c0 Hc0 [Hc0' [Hh' Hb]]; split; last exact Hh'.
by move=> c k j Hc Hk Hj; apply Hb; smt().
qed.

(* Step 2a, dead credentials in the game with independent secrets: a win with a head other than the honest one
   leaves a collision in the Merkle table. *)
lemma G1_dead : hoare [KY.G1(BK(A)).main : true ==> SE.win => SE.winx \/ MK.coll SM.mm].
proof.
proc; inline BK(A, KY.Log(KY.RO), KY.IdealK).guess PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).main; wp.
call (_: built SM.mm ST.tb ST.hs /\ heads SE.own ST.hs /\ (SE.win => SE.winx \/ MK.coll SM.mm)).
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; sp; if; auto.
+ proc; sp; if; last by auto.
  inline *; auto => /> &hr Hb Hh Hw _ r _ Hx.
  have Hg : grows SM.mm{hr} SM.mm{hr}.[x{hr} <- r] by move=> y Hy; rewrite get_setE; smt(domE).
  by split; [exact (built_grow _ _ _ _ Hb Hg) | smt(coll_grow)].
+ by proc; inline *; auto.
+ by proc; auto.
+ proc; inline SE(KY.IdealK).own; sp; if; last by auto.
  wp; call (_: true); first by auto.
  call (_: true); first by inline *; auto.
  by auto => />; smt(heads_ac).
+ by proc; inline *; auto.
+ proc; inline SE(KY.IdealK).close; sp; if; last by auto.
  by wp; call (_: true); [inline *; auto | auto].
+ proc; sp; if; last by auto.
  sp; if; last by auto.
  seq 1 : (built SM.mm ST.tb ST.hs /\ heads SE.own ST.hs /\ (SE.win => SE.winx \/ MK.coll SM.mm) /\
           0 <= n < P /\ map fst p = MK.bits (n %% W) /\
           MK.root (fun x => oget SM.mm.[x]) (n, h) p = r /\
           forall (x : MK.input), x \in MK.allpts (fun x => oget SM.mm.[x]) (n, h) p => x \in SM.mm).
  + ecall (walk_spec (n, h) p SM.mm); skip => /> &hr fd Hb Hh Hw _ Hn0 HnP Hp r mm Hg Hf.
    have [Hr Ha] := Hf (fun x => oget mm.[x]) _; first done.
    split; first exact (built_grow _ _ _ _ Hb Hg).
    split; first smt(coll_grow).
    by split; [rewrite Hr | exact Ha].
  if; last by auto.
  inline SE(KY.IdealK).fin; sp; if; last by auto.
  wp; call (_: true); first by auto.
  call (_: true); first by auto.
  skip => &hr [[-> [-> [_ [-> [[Hb [Hh [Hw [Hn [Hp [Hroot Ha]]]]]] Hrt]]]]] Hcl] hv r2.
  split; first done.
  split; first done.
  move=> [Hwin | [Hhv [Hact Hcom]]]; first by case: (Hw Hwin) => [-> // | -> //].
  case: (SE.own{hr}.[(n{hr}, EX.Hd)] = Some hv) => Hown; first by left; right.
  right; apply (proto_dead SM.mm{hr} ST.tb{hr} ST.hs{hr} n{hr} h{hr} p{hr} Hb Hn Hp _ _ Ha).
  + by have := Hh n{hr} Hn; smt().
  by rewrite Hroot -Hrt.
wp; call build_spec; wp.
inline SE(KY.IdealK).reg; wp.
while ((forall (n0 : int), 0 <= n0 < i => (n0, EX.Hd) \in SE.own) /\ !SE.win).
+ wp; call (_: true); first by auto.
  call (_: true); first by inline *; auto.
  by auto => />; smt(mem_set).
by inline *; auto => />; smt(mem_empty).
qed.

(* The two games agree on everything the adversary sees; secrets are R at (acct j, j) on the left and the
   attempt-indexed random oracle on the right. *)
op relR (r1 r2 : (int * int option, secret) fmap) (sm : (int, secret) fmap) =
  (forall (u : int), r1.[(u, None)] = r2.[(u, None)]) /\
  (forall (j : int), 0 <= j < P => r1.[(acct j, Some j)] = sm.[j] /\ j \in sm).

lemma build_eq : equiv [PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).build ~
                        PG(A, KY.Log(KY.RO), KY.IdealK, EAd(EX.O0(EX.S.RO)), SM).build :
  ={SM.mm, ST.tb, ST.hs} /\ SE.own{1} = EX.V.own{2} ==> ={SM.mm, ST.tb, ST.hs}].
proof.
proc; while (={c, SM.mm, ST.tb, ST.hs}); first by sim.
wp; while (={n, ST.hs} /\ SE.own{1} = EX.V.own{2}); first by inline *; auto.
by auto.
qed.

(* Step 2b: in the game with independent secrets, winx is exactly the win of Exposure.ec's game. *)
lemma G1_EX : equiv [KY.G1(BK(A)).main ~ EX.S.MainD(EX.D0(BE(A)), EX.S.RO).distinguish :
  ={glob A} ==> SE.winx{1} = res{2}].
proof.
proc; inline BK(A, KY.Log(KY.RO), KY.IdealK).guess EX.D0(BE(A), EX.S.RO).distinguish BE(A, EX.O0(EX.S.RO)).run
             PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).main
             PG(A, KY.Log(KY.RO), KY.IdealK, EAd(EX.O0(EX.S.RO)), SM).main; wp.
call (_: ={KY.RO.m, KY.Log.qs, KY.V.ks, SM.mm, ST.mq, ST.tb, ST.hs, ST.nf} /\
         SE.hm{1} = EX.H.m{2} /\ SE.qs{1} = EX.Log.qs{2} /\ SE.own{1} = EX.V.own{2} /\
         SE.cl{1} = EX.V.cl{2} /\ SE.coms{1} = EX.V.coms{2} /\ SE.winx{1} = EX.V.win{2} /\
         EX.V.nf{2} <= ST.nf{2} <= Rv /\ relR KY.R.m{1} KY.R.m{2} EX.S.RO.m{2}).
+ by proc; inline *; sp; if => //; auto.
+ proc; inline *; sp; if => //; auto => /> &1 &2 _ _ Hl Hs _ _ r _.
  have Hd : ((u{2}, None) \in KY.R.m{1}) = ((u{2}, None) \in KY.R.m{2}) by rewrite !domE Hl.
  rewrite Hd; case: ((u{2}, None) \in KY.R.m{2}) => Hin /=.
  + by rewrite Hl.
  split; first by rewrite !get_set_sameE.
  split; first by move=> u1; rewrite !get_setE Hl.
  by move=> j Hj0 HjP; rewrite get_setE /=; apply Hs.
+ by proc; inline *; sp; if => //; auto.
+ by proc; inline *; sp; if => //; auto.
+ by proc; inline *; auto.
+ by proc; auto.
+ proc; inline PO(KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).own PO(KY.Log(KY.RO), KY.IdealK, EAd(EX.O0(EX.S.RO)), SM).own
         SE(KY.IdealK).own EAd(EX.O0(EX.S.RO)).own EX.O0(EX.S.RO).own; sp; if => //.
  inline KY.IdealK.secret; sp; rcondt{1} 1; first by auto => />; smt(acct_rng).
  inline KY.R.o EX.S.RO.get; sp.
  rcondf{1} 2; first by auto => />; smt(domE).
  rcondf{2} 2; first by auto => />; smt(domE).
  inline *; wp; rnd; wp; rnd; skip => /> &1 &2 Hf Hf' Hl Hs Hn0 HnP _ _ r _ r' _.
  have [Heq _] := Hs n{2} _; first done.
  rewrite Heq /=; smt(get_setE).
  by auto.
+ by proc; inline *; auto.
+ proc; inline PO(KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).close PO(KY.Log(KY.RO), KY.IdealK, EAd(EX.O0(EX.S.RO)), SM).close
         SE(KY.IdealK).close EAd(EX.O0(EX.S.RO)).close EX.O0(EX.S.RO).close; sp; if => //; last by auto.
  inline KY.IdealK.secret; sp; rcondt{1} 1; first by auto => />; smt(acct_rng).
  inline KY.R.o EX.S.RO.get; sp.
  rcondf{1} 2; first by auto => />; smt(domE).
  rcondf{2} 2; first by auto => />; smt(domE).
  auto => /> &1 &2 Hf Hf' Hl Hs Hn0 HnP _ r _.
  by have [Heq _] := Hs n{2} _; [done | rewrite Heq].
+ proc; sp; if => //.
  sp; if => //; last by auto => /> /#.
  seq 1 1 : (={r, n, a, s, h, p, KY.RO.m, KY.Log.qs, KY.V.ks, SM.mm, ST.mq, ST.tb, ST.hs, ST.nf} /\
           SE.hm{1} = EX.H.m{2} /\ SE.qs{1} = EX.Log.qs{2} /\ SE.own{1} = EX.V.own{2} /\
           SE.cl{1} = EX.V.cl{2} /\ SE.coms{1} = EX.V.coms{2} /\ SE.winx{1} = EX.V.win{2} /\
           EX.V.nf{2} < ST.nf{2} <= Rv /\ relR KY.R.m{1} KY.R.m{2} EX.S.RO.m{2}).
  + by call (_: ={SM.mm}); [sim | auto => /> /#].
  if => //; last by auto => /> /#.
  inline SE(KY.IdealK).fin EAd(EX.O0(EX.S.RO)).fin EX.O0(EX.S.RO).fin.
  sp; rcondt{2} 1; first by auto => /> /#.
  sp; if => //; last by auto => /> /#.
  by inline SE(KY.IdealK).hc EX.H.o; wp; rnd; wp; rnd; auto => /> /#.
call build_eq; wp.
swap{2} [15..19] -14.
inline SE(KY.IdealK).reg SE(KY.IdealK).init SM.init KY.RO.init KY.R.init KY.Log(KY.RO).init EX.S.RO.init
       EX.H.init EX.Log(EX.H).init.
while (={i} /\ 0 <= i{2} <= P /\ SE.hm{1} = EX.H.m{2} /\ SE.own{1} = EX.V.own{2} /\
       (forall (j : int), 0 <= j < i{2} => KY.R.m{1}.[(acct j, Some j)] = EX.S.RO.m{2}.[j] /\ j \in EX.S.RO.m{2}) /\
       (forall (x : int * int option), x \in KY.R.m{1} => exists (j : int), 0 <= j < i{2} /\ x = (acct j, Some j)) /\
       (forall (j : int), j \in EX.S.RO.m{2} => 0 <= j < i{2})).
+ inline KY.IdealK.secret; sp; rcondt{1} 1; first by auto => />; smt(acct_rng).
  inline *; auto => /> &1 &2 Hi0 HiP Hs Hd Hr HiP' r0 _.
  have Hn2 : i{2} \notin EX.S.RO.m{2} by apply/negP => /Hr /#.
  have Hn1 : (acct i{2}, Some i{2}) \notin KY.R.m{1}.
  + by apply/negP => /Hd [j [Hj Hx]]; smt().
  rewrite Hn2 Hn1 /= !get_set_sameE /= => r1 _.
  have Hdom : forall (x2 : int * int option), x2 \in KY.R.m{1}.[(acct i{2}, Some i{2}) <- r0] =>
                exists (j0 : int), 0 <= j0 < i{2} + 1 /\ x2 = (acct j0, Some j0).
  + move=> x2; rewrite mem_set => -[/Hd [j [Hj Hx]] | ->]; [exists j | exists i{2}]; smt().
  have Hrel : forall (j0 : int), 0 <= j0 => j0 < i{2} + 1 =>
                KY.R.m{1}.[(acct i{2}, Some i{2}) <- r0].[(acct j0, Some j0)] = EX.S.RO.m{2}.[i{2} <- r0].[j0] /\
                j0 \in EX.S.RO.m{2}.[i{2} <- r0].
  + move=> j0 Ha Hb; rewrite !get_setE mem_set; case: (j0 = i{2}) => [-> // | Hne].
    have -> /= : (acct j0, Some j0) <> (acct i{2}, Some i{2}) by smt().
    by apply Hs; smt().
  have Hr' : forall (j0 : int), j0 \in EX.S.RO.m{2}.[i{2} <- r0] => 0 <= j0 /\ (0 <= j0 => j0 < i{2} + 1).
  + by move=> j0; rewrite mem_set => -[/Hr | ->]; smt().
  case: ((r0, (i{2}, EX.Hd)) \in EX.H.m{2}) => Hk /=.
  + by do! split; smt().
  by do! split; smt().
auto => /> ks _; split; first by smt(P_ge0 mem_empty).
move=> mL mR iR _ HiP Hi0 HiP' Hs Hd Hr; split; first exact Rv_ge0.
split.
+ move=> u0; rewrite emptyE; case: ((u0, None) \in mL) => [/Hd [j [_ /= //]] | Hn].
  by move: Hn; rewrite domE /=.
by move=> j Hj0 HjP; apply Hs; smt().
qed.

(* Step 2c: the protocol's Merkle table is Merkle.ec's collision game, with the query log never full: the build
   makes C(2W-1) queries, the adversary at most qm, and each checked reveal D+1. *)
lemma qt_eq : MK.qt = qm + C * (2 * W - 1) + Rv * (D + 1) + 2 * (D + 1) by rewrite /MK.qt.

lemma pw (k : int) : 0 <= k <= D => 2 ^ (D + 1 - k) = 2 * 2 ^ (D - k) /\ 0 < 2 ^ (D - k).
proof.
move=> Hk; have -> : D + 1 - k = (D - k) + 1 by ring.
by rewrite Ring.IntID.exprS 1:/# StdOrder.IntOrder.expr_gt0.
qed.

lemma cnt_lt (c k j : int) : 0 <= c < C => 0 <= k <= D => 0 <= j < 2 ^ (D - k) =>
  c * (2 * W - 1) + 2 * W - 2 ^ (D + 1 - k) + j < MK.qt.
proof.
move=> Hc Hk Hj; have [H2 H3] := pw k Hk; rewrite qt_eq H2.
have : c * (2 * W - 1) <= (C - 1) * (2 * W - 1) by apply StdOrder.IntOrder.ler_wpmul2r; smt(W_gt0).
smt(W_gt0 qm_ge0 D_ge0 Rv_ge0).
qed.

lemma size_bits (i : int) : size (MK.bits i) = D.
proof. by rewrite /MK.bits size_mkseq; smt(D_ge0). qed.

lemma mo_eq (n0 : int) : equiv [SM.o ~ MK.Log(MK.ROI).o :
  ={x} /\ SM.mm{1} = MK.RO.m{2} /\ size MK.Log.qs{2} = n0 /\ n0 < MK.qt ==>
  ={res} /\ SM.mm{1} = MK.RO.m{2} /\ size MK.Log.qs{2} = n0 + 1].
proof.
proc; rcondt{2} 2; first by auto.
by inline *; auto => />; smt().
qed.

lemma walk_mk (b : int) : equiv [PO(KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).walk ~
                                 PO(KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), MK.Log(MK.ROI)).walk :
  ={d, p} /\ SM.mm{1} = MK.RO.m{2} /\ size MK.Log.qs{2} + size p{2} + 1 <= b /\ b <= MK.qt ==>
  ={res} /\ SM.mm{1} = MK.RO.m{2} /\ size MK.Log.qs{2} <= b].
proof.
proc; while (={c, p} /\ SM.mm{1} = MK.RO.m{2} /\ size MK.Log.qs{2} + size p{2} <= b /\ b <= MK.qt).
+ wp; exlim (size MK.Log.qs{2}) => n0; call (mo_eq n0).
  by auto => />; smt(size_behead size_ge0 size_eq0).
by exlim (size MK.Log.qs{2}) => n0; call (mo_eq n0); auto => />; smt(size_ge0).
qed.

lemma build_mk : equiv [PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).build ~
                        PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), MK.Log(MK.ROI)).build :
  ={ST.hs, ST.tb, glob SE} /\ SM.mm{1} = MK.RO.m{2} /\ MK.Log.qs{2} = [] ==>
  ={ST.hs, ST.tb, glob SE} /\ SM.mm{1} = MK.RO.m{2} /\ size MK.Log.qs{2} = C * (2 * W - 1)].
proof.
proc.
while (={c, ST.hs, ST.tb, glob SE} /\ SM.mm{1} = MK.RO.m{2} /\ 0 <= c{2} <= C /\
       size MK.Log.qs{2} = c{2} * (2 * W - 1)).
+ wp; while (={c, k, ST.hs, ST.tb, glob SE} /\ SM.mm{1} = MK.RO.m{2} /\ 0 <= c{2} < C /\ 0 <= k{2} <= D + 1 /\
             size MK.Log.qs{2} = c{2} * (2 * W - 1) + 2 * W - 2 ^ (D + 1 - k{2})).
  + wp; while (={c, k, j, ST.hs, ST.tb, glob SE} /\ SM.mm{1} = MK.RO.m{2} /\ 0 <= c{2} < C /\ 0 <= k{2} <= D /\
               0 <= j{2} <= 2 ^ (D - k{2}) /\
               size MK.Log.qs{2} = c{2} * (2 * W - 1) + 2 * W - 2 ^ (D + 1 - k{2}) + j{2}).
    + wp; exlim (size MK.Log.qs{2}) => n0; call (mo_eq n0).
      by auto => />; smt(cnt_lt).
    auto => /> &2 Hc0 HcC Hk0 _ Hs HkD; have [H2 H3] := pw k{2} _; first smt().
    split; first smt().
    move=> qs j _ Hj Hj0 HjW Hq; split; first smt().
    have -> : D + 1 - (k{2} + 1) = D - k{2} by ring.
    smt().
  auto => /> &2 Hc0 _ Hs HcC.
  have HW : 2 ^ (D + 1) = 2 * W by rewrite /W Ring.IntID.exprS; smt(D_ge0).
  split; first smt(D_ge0).
  move=> qs k _ Hk Hk0 HkD Hq; have Hk1 : k = D + 1 by smt().
  move: Hq; rewrite Hk1 (_ : D + 1 - (D + 1) = 0) 1:/# Ring.IntID.expr0; smt().
wp; while (={n, ST.hs, ST.tb, glob SE} /\ SM.mm{1} = MK.RO.m{2} /\ MK.Log.qs{2} = []).
+ by inline *; auto.
by auto => />; smt(C_ge0).
qed.

lemma G1_MK : equiv [KY.G1(BK(A)).main ~ MK.CR(BM(A)).main : ={glob A} ==> SM.mm{1} = MK.RO.m{2}].
proof.
proc; inline BK(A, KY.Log(KY.RO), KY.IdealK).guess BM(A, MK.Log(MK.ROI)).run
             PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), SM).main
             PG(A, KY.Log(KY.RO), KY.IdealK, SE(KY.IdealK), MK.Log(MK.ROI)).main; wp.
call (_: ={KY.RO.m, KY.Log.qs, KY.V.ks, KY.R.m, ST.mq, ST.tb, ST.hs, ST.nf, glob SE} /\
         SM.mm{1} = MK.RO.m{2} /\ 0 <= ST.mq{2} <= qm /\
         0 <= ST.nf{2} <= Rv /\ size MK.Log.qs{2} <= C * (2 * W - 1) + ST.mq{2} + ST.nf{2} * (D + 1)).
+ by proc; inline *; sp; if => //; auto.
+ by proc; inline *; sp; if => //; auto.
+ by proc; inline *; sp; if => //; auto.
+ proc; sp; if => //; wp; exlim (size MK.Log.qs{2}) => n0; call (mo_eq n0).
  by auto => />; rewrite qt_eq; smt(D_ge0).
+ by proc; inline *; auto.
+ by proc; auto.
+ by proc; inline *; sim />.
+ by proc; inline *; sim />.
+ by proc; inline *; sim />.
+ proc; sp; if => //; sp; if => //; last by auto => />; smt(D_ge0).
  seq 1 1 : (={r, n, a, s, h, p, KY.RO.m, KY.Log.qs, KY.V.ks, KY.R.m, ST.mq, ST.tb, ST.hs, ST.nf, glob SE} /\
             SM.mm{1} = MK.RO.m{2} /\ 0 <= ST.mq{2} <= qm /\ 0 <= ST.nf{2} <= Rv /\
             size MK.Log.qs{2} <= C * (2 * W - 1) + ST.mq{2} + ST.nf{2} * (D + 1)).
  + exlim ST.mq{2}, ST.nf{2} => m0 f0; call (walk_mk (C * (2 * W - 1) + m0 + f0 * (D + 1))).
    auto => /> &1 &2 *.
    have Hsp : size p{2} = D by smt(size_map size_bits).
    by rewrite qt_eq; smt(D_ge0 Rv_ge0).
  by inline *; sim />.
call build_mk; wp.
call (_: ={glob SE, KY.R.m, KY.RO.m, KY.Log.qs, KY.V.ks}); first by sim.
by inline *; auto => />; smt(C_ge0 W_gt0 qm_ge0 Rv_ge0).
qed.

lemma G1_coll &m : Pr[KY.G1(BK(A)).main() @ &m : MK.coll SM.mm] <= MK.qt%r * (MK.qt%r * eps_d).
proof.
have -> : Pr[KY.G1(BK(A)).main() @ &m : MK.coll SM.mm] = Pr[MK.CR(BM(A)).main() @ &m : MK.coll MK.RO.m].
+ by byequiv G1_MK => // &1 &2 ->.
exact (MK.cr_bound (BM(A)) &m).
qed.

lemma G1_winx &m : Pr[KY.G1(BK(A)).main() @ &m : SE.winx] <= P%r * (qh%r * eps_s) + (qh + 2 * Rv)%r * ((Kc + 1)%r * eps_d).
proof.
have -> : Pr[KY.G1(BK(A)).main() @ &m : SE.winx] = Pr[EX.S.MainD(EX.D0(BE(A)), EX.S.RO).distinguish() @ &m : res].
+ by byequiv G1_EX => //.
exact (EX.win_bound (BE(A)) BE_ll &m).
qed.

lemma G1_split &m : Pr[KY.G1(BK(A)).main() @ &m : res] <=
  Pr[KY.G1(BK(A)).main() @ &m : SE.winx] + Pr[KY.G1(BK(A)).main() @ &m : MK.coll SM.mm].
proof.
have h : Pr[KY.G1(BK(A)).main() @ &m : res] <= Pr[KY.G1(BK(A)).main() @ &m : SE.winx \/ MK.coll SM.mm].
+ byequiv (_: ={glob A} ==> ={SE.win, SE.winx, SM.mm} /\ res{1} = SE.win{1} /\
                            (SE.win{2} => SE.winx{2} \/ MK.coll SM.mm{2})) => //.
  + conseq (_: ={glob A} ==> ={SE.win, SE.winx, SM.mm} /\ res{1} = SE.win{1}) _ G1_dead => //.
    proc; inline BK(A, KY.Log(KY.RO), KY.IdealK).guess; wp.
    by conseq (_: ={glob A} ==> ={SE.win, SE.winx, SM.mm}) => //; sim.
move: h; rewrite Pr[mu_or]; smt(mu_bounded).
qed.

(* The protocol theorem: the real experiment, against any adversary within the query budgets. *)
lemma protocol_bound &m : Pr[KY.G0(BK(A)).main() @ &m : res] <=
  qk%r * U%r * eps_k + (U * U)%r * eps_k + P%r * (qh%r * eps_s) + (qh + 2 * Rv)%r * ((Kc + 1)%r * eps_d) +
  MK.qt%r * (MK.qt%r * eps_d).
proof.
have h1 := key_step &m; have h2 := G1_split &m; have h3 := G1_winx &m; have h4 := G1_coll &m.
smt().
qed.

end section.
