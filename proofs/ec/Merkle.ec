(* FR-CCR, the Merkle step (binding of the per-attempt tree), machine-checked in EasyCrypt
   (classical random oracle model).

   Part 1 (root_coll), no probability. Leaves and inner nodes are hashed under distinct input shapes. If two
   different leaves, with authentication paths for the same position (the same left/right bits), reach the same
   root, then two different hashed inputs on those paths share a hash value.

   Part 2 (cr_bound). Any adversary making at most qt oracle queries leaves a collision in the oracle's table with
   probability at most qt * qt * eps_d.

   Theorem (merkle_bound). A forger with q queries that outputs two different leaves with paths of depth at most D
   for the same position, both of which the verifier accepts against one root, succeeds with probability at most
   qt * qt * eps_d, where qt = q + 2 (D + 1) counts the verifier's own hashing as well. *)

require import AllCore List FMap Distr StdOrder StdBigop FelTactic IntDiv.
import StdOrder.RealOrder.

type data, digest.

type input = [ Lf of data | Nd of digest & digest ].

type path = (bool * digest) list.

op ddig  : digest distr.
op eps_d : real.
op q     : int.
op D     : int.

axiom ddig_ll : is_lossless ddig.
axiom ddig_le : forall x, mu1 ddig x <= eps_d.
axiom q_ge0   : 0 <= q.
axiom D_ge0   : 0 <= D.

op qt = q + 2 * (D + 1).

lemma qt_ge0 : 0 <= qt by smt(q_ge0 D_ge0).

lemma eps_ge0 : 0%r <= eps_d.
proof. by have := ddig_le witness; smt(ge0_mu). qed.

(* One step up the tree: the bit says whether the sibling sits on the left. *)
op step (c : digest) (e : bool * digest) : input = if e.`1 then Nd e.`2 c else Nd c e.`2.

op climb (h : input -> digest) (c : digest) (p : path) : digest =
  with p = "[]"      => c
  with p = (::) e p' => climb h (h (step c e)) p'.

op pts (h : input -> digest) (c : digest) (p : path) : input list =
  with p = "[]"      => []
  with p = (::) e p' => step c e :: pts h (h (step c e)) p'.

op root (h : input -> digest) (d : data) (p : path) = climb h (h (Lf d)) p.

op allpts (h : input -> digest) (d : data) (p : path) = Lf d :: pts h (h (Lf d)) p.

lemma climb_coll (h : input -> digest) (p1 p2 : path) (c1 c2 : digest) :
  map fst p1 = map fst p2 => climb h c1 p1 = climb h c2 p2 => c1 <> c2 =>
  exists x y, x \in pts h c1 p1 /\ y \in pts h c2 p2 /\ x <> y /\ h x = h y.
proof.
elim: p1 p2 c1 c2 => [|e1 p1 IH] [|e2 p2] c1 c2 //=.
move=> [He Hp] Hc Hne.
case: (h (step c1 e1) = h (step c2 e2)) => Hh.
+ exists (step c1 e1) (step c2 e2) => /=.
  split; last done.
  rewrite /step He; case: (e2.`1) => _ /=.
  + smt().
  smt().
have [x y [#] Hx Hy Hxy Hh'] := IH p2 _ _ Hp Hc Hh.
by exists x y; smt().
qed.

lemma root_coll (h : input -> digest) (d1 d2 : data) (p1 p2 : path) :
  map fst p1 = map fst p2 => d1 <> d2 => root h d1 p1 = root h d2 p2 =>
  exists x y, x \in allpts h d1 p1 /\ y \in allpts h d2 p2 /\ x <> y /\ h x = h y.
proof.
rewrite /root /allpts => Hp Hd Hr.
case: (h (Lf d1) = h (Lf d2)) => Hh.
+ by exists (Lf d1) (Lf d2) => /=.
have [x y [#] Hx Hy Hxy Hh'] := climb_coll h p1 p2 _ _ Hp Hr Hh.
by exists x y; smt().
qed.

module type Oracle = {
  proc o(x : input) : digest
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

(* The same oracle with ghost bookkeeping: vs lists every value handed out, bad is set when a fresh value repeats one. *)
module ROI : Oracle = {
  var bad : bool
  var vs  : digest list
  var cnt : int

  proc o(x : input) : digest = {
    var r;
    r <$ ddig;
    if (x \notin RO.m) {
      RO.m.[x] <- r;
      if (r \in vs) { bad <- true; }
      vs <- r :: vs;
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
    if (size qs < qt) {
      qs <- x :: qs;
      r <@ O.o(x);
    }
    return r;
  }
}.

module type CAdv (O : Oracle) = {
  proc run() : bool {O.o}
}.

op coll (m : (input, digest) fmap) =
  exists x y, x \in m /\ y \in m /\ x <> y /\ m.[x] = m.[y].

module CR (B : CAdv) = {
  proc main() : bool = {
    var b;
    RO.init();
    Log(ROI).init();
    ROI.bad <- false;
    ROI.vs <- [];
    ROI.cnt <- 0;
    b <@ B(Log(ROI)).run();
    return b;
  }
}.

section Collision.

declare module B <: CAdv {-RO, -ROI, -Log}.

lemma CR_bad : hoare [CR(B).main : true ==> coll RO.m => ROI.bad].
proof.
proc.
call (_: (forall (x : input), x \in RO.m => oget RO.m.[x] \in ROI.vs) /\
         (forall (x y : input), x \in RO.m => y \in RO.m => x <> y => RO.m.[x] = RO.m.[y] => ROI.bad)).
+ proc; inline *; sp; if; auto => />; smt(get_setE mem_set domE).
inline *; auto => />; smt(mem_empty).
qed.

lemma CR_cnt : hoare [CR(B).main : true ==> ROI.cnt <= qt].
proof.
proc.
call (_: ROI.cnt <= size Log.qs /\ size Log.qs <= qt).
+ by proc; inline *; sp; if; auto => /> /#.
inline *; auto => />; smt(qt_ge0).
qed.

lemma cr_bound &m : Pr[CR(B).main() @ &m : coll RO.m] <= qt%r * (qt%r * eps_d).
proof.
have h1 : Pr[CR(B).main() @ &m : coll RO.m] <= Pr[CR(B).main() @ &m : ROI.bad].
+ byequiv (_: ={glob B} ==> ={RO.m, ROI.bad} /\ (coll RO.m{2} => ROI.bad{2})) => //.
  + by conseq (_: _ ==> ={RO.m, ROI.bad}) _ CR_bad => //; sim.
have h2 : Pr[CR(B).main() @ &m : ROI.bad] = Pr[CR(B).main() @ &m : ROI.bad /\ ROI.cnt <= qt].
+ byequiv (_: ={glob B} ==> ={ROI.bad, ROI.cnt} /\ ROI.cnt{2} <= qt) => //.
  conseq (_: _ ==> ={ROI.bad, ROI.cnt}) _ CR_cnt => //.
  by sim.
move: h1; rewrite h2 => h1; apply (ler_trans _ _ _ h1).
fel 5 ROI.cnt (fun _ => qt%r * eps_d) qt ROI.bad
    [Log(ROI).o : (size Log.qs < qt); ROI.o : true] (size ROI.vs <= ROI.cnt) => //.
+ by rewrite Bigreal.sumri_const; smt(qt_ge0).
+ by inline *; auto.
+ proc; wp; rnd (fun r => r \in ROI.vs). skip => /> &hr Hc0 Hc1 Hnb Hvs.
  + apply (ler_trans ((size ROI.vs{hr})%r * eps_d)).
    + by apply mu_mem_le_mu1 => x; apply ddig_le.
    by apply ler_wpmul2r; [exact eps_ge0 | smt()].
  + move=> _; smt(eps_ge0 qt_ge0).
move=> c; proc; auto => /> /#.
qed.

end section Collision.

module type Forger (O : Oracle) = {
  proc forge() : data * path * data * path {O.o}
}.

(* The forger gets q queries; the verifier hashes through the same oracle. *)
module LogA (O : Oracle) : Oracle = {
  var qs : input list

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

module MB (A : Forger) (O : Oracle) = {
  proc walk(d : data, p : path) : digest = {
    var c;
    c <@ O.o(Lf d);
    while (p <> []) {
      c <@ O.o(step c (head witness p));
      p <- behead p;
    }
    return c;
  }

  proc run() : bool = {
    var d1, p1, d2, p2, r1, r2, b;
    LogA.qs <- [];
    (d1, p1, d2, p2) <@ A(LogA(O)).forge();
    b <- false;
    if (size p1 <= D /\ size p2 <= D /\ map fst p1 = map fst p2 /\ d1 <> d2) {
      r1 <@ walk(d1, p1);
      r2 <@ walk(d2, p2);
      b <- r1 = r2;
    }
    return b;
  }
}.

section Merkle.

declare module A <: Forger {-RO, -ROI, -Log, -LogA}.

lemma walk_spec (d0 : data) (p0 : path) (m0 : (input, digest) fmap) (n0 : int) :
  hoare [MB(A, Log(ROI)).walk :
           d = d0 /\ p = p0 /\ RO.m = m0 /\ size Log.qs = n0 /\ n0 + size p0 + 1 <= qt ==>
           size Log.qs = n0 + size p0 + 1 /\
           (forall (x : input), x \in m0 => RO.m.[x] = m0.[x]) /\
           forall (h : input -> digest), (forall (x : input), x \in RO.m => h x = oget RO.m.[x]) =>
             res = root h d0 p0 /\ forall (x : input), x \in allpts h d0 p0 => x \in RO.m].
proof.
proc; inline Log(ROI).o ROI.o.
while (size Log.qs + size p <= qt /\ size Log.qs = n0 + size p0 + 1 - size p /\
       (forall (x : input), x \in m0 => RO.m.[x] = m0.[x]) /\
       forall (h : input -> digest), (forall (x : input), x \in RO.m => h x = oget RO.m.[x]) =>
         root h d0 p0 = climb h c p /\
         forall (x : input), x \in allpts h d0 p0 => x \in RO.m \/ x \in pts h c p).
+ sp; rcondt 1; first by auto => />; smt(size_ge0 size_eq0).
  auto => />.
  move=> &hr Hb Hs Hm0 Hinv Hp r _.
  have [e p' Hep] : exists e p', p{hr} = e :: p'.
  + by move: Hp; case: (p{hr}) => // e p' _; exists e p'.
  move: Hb Hs Hinv; rewrite Hep /= => Hb Hs Hinv.
  split.
  + move=> Hfresh; do! split; 1,2: smt().
    + move=> x Hx; rewrite get_setE; smt(domE).
    move=> h Hh.
    have Hh0 : forall x, x \in RO.m{hr} => h x = oget RO.m{hr}.[x].
    + move=> x Hx; rewrite (Hh x); first by rewrite mem_set Hx.
      rewrite get_setE; smt().
    have [Hr Hpts] := Hinv h Hh0.
    have Hst : h (step c{hr} e) = r.
    + by rewrite (Hh (step c{hr} e)); [rewrite mem_set | rewrite get_set_sameE].
    rewrite get_set_sameE /= -Hst; split; first done.
    by move=> x Hx; rewrite mem_set; have := Hpts x Hx; smt().
  move=> Hin; do! split; 1,2: smt().
  move=> h Hh; have [Hr Hpts] := Hinv h Hh.
  have Hst : h (step c{hr} e) = oget RO.m{hr}.[step c{hr} e] by apply Hh.
  rewrite -Hst; split; first done.
  by move=> x Hx; have := Hpts x Hx; smt().
sp; rcondt 1; first by auto => />; smt(size_ge0).
auto => />.
move=> &hr Hb r _.
have Hend : forall (qs : input list) (m : (input, digest) fmap) (c0 : digest),
  (forall (h : input -> digest), (forall (x3 : input), x3 \in m => h x3 = oget m.[x3]) =>
     root h d0 p0 = c0 /\ forall (x3 : input), x3 \in allpts h d0 p0 => x3 \in m) =>
  forall (h : input -> digest), (forall (x3 : input), x3 \in m => h x3 = oget m.[x3]) =>
     c0 = root h d0 p0 /\ forall (x3 : input), x3 \in allpts h d0 p0 => x3 \in m.
+ by move=> qs m c0 Hf h Hh; have [Hr Ha] := Hf h Hh; split; [rewrite Hr | exact Ha].
split.
+ move=> Hfresh; split.
  + do! split; 1,2: smt().
    + by move=> x Hx; rewrite get_setE; smt().
    move=> h Hh.
    have Hl : h (Lf d0) = r.
    + by rewrite (Hh (Lf d0)); [rewrite mem_set | rewrite get_set_sameE].
    rewrite get_set_sameE /= -Hl /root /allpts /=; do? split => //.
    by move=> x [-> | Hx]; [left; rewrite mem_set | right].
  by move=> qs m c0 _ _ _ Hf; apply (Hend qs).
move=> Hin; split.
+ do! split; 1,2: smt().
  move=> h Hh; rewrite /root /allpts /=.
  have -> : h (Lf d0) = oget m0.[Lf d0] by apply Hh.
  do? split => //.
  by move=> x [-> | Hx]; [left | right].
by move=> qs m c0 _ _ _ Hf; apply (Hend qs).
qed.


lemma MB_coll : hoare [CR(MB(A)).main : true ==> res => coll RO.m].
proof.
proc; inline MB(A, Log(ROI)).run.
seq 7 : (size Log.qs <= q).
+ call (_: size Log.qs <= size LogA.qs /\ size LogA.qs <= q).
  + proc; sp; if; last by auto.
    inline *; sp; if; auto => />; smt(size_ge0).
  by inline *; auto => />; smt(q_ge0).
sp; wp; if; last by auto.
wp.
ecall (walk_spec d2 p2 RO.m (size Log.qs)).
ecall (walk_spec d1 p1 RO.m (size Log.qs)).
skip => />.
move=> &hr Hq Hd1 Hd2 Hf Hne; split; first by rewrite /qt; smt(size_ge0).
move=> _ r qs m Hqs Hm1 H1; split; first by rewrite /qt; smt(size_ge0).
move=> _ qs0 m2 Hqs0 Hm2 H2.
pose h := fun (x : input) => oget m2.[x].
have Hh2 : forall (x : input), x \in m2 => h x = oget m2.[x] by done.
have Hh1 : forall (x : input), x \in m => h x = oget m.[x] by move=> x Hx; rewrite /h Hm2.
have [Hr1 Ha1] := H1 h Hh1.
have [Hr2 Ha2] := H2 h Hh2.
have [x y [#] Hx Hy Hxy Hhxy] := root_coll h d1{hr} d2{hr} p1{hr} p2{hr} Hf Hne _.
+ by rewrite -Hr1 -Hr2.
have Hxm : x \in m2 by have := Ha1 x Hx; smt(domE).
have Hym : y \in m2 by apply Ha2.
by exists x y; do! split => //; move: Hhxy; rewrite /h; smt(domE).
qed.

lemma merkle_bound &m : Pr[CR(MB(A)).main() @ &m : res] <= qt%r * (qt%r * eps_d).
proof.
have h1 : Pr[CR(MB(A)).main() @ &m : res] <= Pr[CR(MB(A)).main() @ &m : coll RO.m].
+ byequiv (_: ={glob A} ==> ={res, RO.m} /\ (res{2} => coll RO.m{2})) => //.
  by conseq (_: _ ==> ={res, RO.m}) _ MB_coll => //; sim.
by apply (ler_trans _ _ _ h1); apply (cr_bound (MB(A))).
qed.

end section Merkle.

(* Part 3, no probability: the honest tree and dead credentials.

   An honest tree of depth D over leaves dat 0 .. dat (2^D - 1) is recorded as a table T: T (k, j) is node j of
   level k, level 0 being the leaf hashes and T (D, 0) the root. Node j of level k > 0 is the hash of the point
   Nd (T (k-1, 2j)) (T (k-1, 2j+1)); node j of level 0 is the hash of Lf (dat j). hpathT T i is the authentication
   path of leaf i read off the table, and bits i its left/right bits, which depend on i alone.

   climb_tree: if the hash agrees with the table at every tree point, the honest path of every leaf climbs to the
   root, and every point on the way is a tree point.

   dead_cred (Lemma c of the paper): a reveal at position i whose leaf differs from the honest one, with a path that
   has the honest bits and climbs to the honest root, yields two different points with equal hashes, one on its own
   path and one on the honest path. *)

op tptT (T : int * int -> digest) (dat : int -> data) (k j : int) : input =
  if k = 0 then Lf (dat j) else Nd (T (k - 1, 2 * j)) (T (k - 1, 2 * j + 1)).

op hedgeT (T : int * int -> digest) (i t : int) : bool * digest =
  (i %/ 2 ^ t %% 2 = 1, T (t, if i %/ 2 ^ t %% 2 = 1 then i %/ 2 ^ t - 1 else i %/ 2 ^ t + 1)).

op hpathT (T : int * int -> digest) (i : int) : path = mkseq (hedgeT T i) D.

op bits (i : int) : bool list = mkseq (fun t => i %/ 2 ^ t %% 2 = 1) D.

op treeok (h : input -> digest) (T : int * int -> digest) (dat : int -> data) =
  forall (k j : int), 0 <= k <= D => 0 <= j < 2 ^ (D - k) => h (tptT T dat k j) = T (k, j).

op istpt (T : int * int -> digest) (dat : int -> data) (x : input) =
  exists (k j : int), 0 <= k <= D /\ 0 <= j < 2 ^ (D - k) /\ x = tptT T dat k j.

lemma hpath_bits (T : int * int -> digest) (i : int) : map fst (hpathT T i) = bits i.
proof. by rewrite /hpathT /bits map_mkseq. qed.

lemma idx_range (i k : int) : 0 <= i < 2 ^ D => 0 <= k <= D => 0 <= i %/ 2 ^ k < 2 ^ (D - k).
proof.
move=> Hi Hk; have Hp : 0 < 2 ^ k by apply StdOrder.IntOrder.expr_gt0.
split; first by apply divz_ge0 => //; smt().
move=> _; rewrite ltz_divLR // -Ring.IntID.exprD_nneg; smt().
qed.

lemma idx_step (i k : int) : 0 <= k => i %/ 2 ^ (k + 1) = i %/ 2 ^ k %/ 2.
proof. by move=> Hk; rewrite Ring.IntID.exprS // divzMl //; smt(StdOrder.IntOrder.expr_ge0). qed.

lemma climb_from (h : input -> digest) (T : int * int -> digest) (dat : int -> data) (i : int) :
  0 <= i < 2 ^ D => treeok h T dat =>
  forall (n : int), 0 <= n <= D =>
    climb h (T (D - n, i %/ 2 ^ (D - n))) (mkseq (fun t => hedgeT T i (D - n + t)) n) = T (D, 0) /\
    forall (x : input), x \in pts h (T (D - n, i %/ 2 ^ (D - n))) (mkseq (fun t => hedgeT T i (D - n + t)) n) =>
      istpt T dat x.
proof.
move=> Hi Ht; elim/natind => [n Hn | n Hn IH] Hb.
+ have -> : n = 0 by smt().
  rewrite mkseq0 /=; have := idx_range i D Hi _; first smt(D_ge0).
  by rewrite /= Ring.IntID.expr0 divz_small; smt().
rewrite mkseqSr //=.
pose k := D - (n + 1); pose idx := i %/ 2 ^ k.
have Hk : 0 <= k < D by smt().
have Hix := idx_range i k Hi _; first smt().
have Hnx := idx_range i (k + 1) Hi _; first smt().
have Hst : step (T (k, idx)) (hedgeT T i k) = tptT T dat (k + 1) (idx %/ 2).
+ rewrite /step /hedgeT /tptT /= (_ : k + 1 <> 0) /=; first smt().
  case: (idx %% 2 = 1) => Hodd /=; smt(divz_eq modz_ge0 ltz_pmod).
have Hv : h (step (T (k, idx)) (hedgeT T i k)) = T (k + 1, i %/ 2 ^ (k + 1)).
+ by rewrite Hst idx_step 1:/# Ht; smt(idx_step).
have Hkn : D - n = k + 1 by smt().
have Hf : ((fun t => hedgeT T i (k + t)) \o ((+) 1)) = (fun t => hedgeT T i (D - n + t)).
+ by apply fun_ext => t; rewrite /(\o) /= Hkn; congr; ring.
have [IH1 IH2] := IH _; first smt().
rewrite Hf Hv -Hkn.
split; first exact IH1.
move=> x [-> | Hx]; last exact (IH2 x Hx).
by rewrite Hst; exists (k + 1) (idx %/ 2); smt(idx_step).
qed.

lemma climb_tree (h : input -> digest) (T : int * int -> digest) (dat : int -> data) (i : int) :
  0 <= i < 2 ^ D => treeok h T dat =>
  climb h (h (Lf (dat i))) (hpathT T i) = T (D, 0) /\
  forall (x : input), x \in allpts h (dat i) (hpathT T i) => istpt T dat x.
proof.
move=> Hi Ht.
have Hl : h (Lf (dat i)) = T (0, i %/ 2 ^ 0).
+ by rewrite Ring.IntID.expr0 divz1 -Ht; [smt(D_ge0) | smt() | rewrite /tptT].
have [H1 H2] := climb_from h T dat i Hi Ht D _; first smt(D_ge0).
have Hp : hpathT T i = mkseq (fun t => hedgeT T i (D - D + t)) D.
+ by rewrite /hpathT; congr; apply fun_ext => t /=.
rewrite /allpts Hl Hp /=; split; first exact H1.
move=> x [-> | Hx]; last exact (H2 x Hx).
by exists 0 i; rewrite /tptT /=; smt(D_ge0).
qed.

lemma dead_cred (h : input -> digest) (T : int * int -> digest) (dat : int -> data) (i : int) (d : data) (p : path) :
  0 <= i < 2 ^ D => treeok h T dat => map fst p = bits i => d <> dat i => root h d p = T (D, 0) =>
  exists x y, x \in allpts h d p /\ y \in allpts h (dat i) (hpathT T i) /\ x <> y /\ h x = h y.
proof.
move=> Hi Ht Hb Hd Hr.
have [Hc _] := climb_tree h T dat i Hi Ht.
apply (root_coll h d (dat i) p (hpathT T i)); first by rewrite hpath_bits.
+ exact Hd.
by rewrite Hr /root Hc.
qed.
