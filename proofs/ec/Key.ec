(* FR-CCR, the key step (keyed hashing as a random function), machine-checked in EasyCrypt
   (classical random oracle model).

   Setting. There are U honest accounts with keys k_u drawn independently from dkey. In the real game an account's
   label is H(Lab k_u) and its secrets are H(Sec k_u j). In the ideal game both come from a separate random function
   R indexed by (u, j), so they are independent of the keys and of H. The adversary may ask for any label and any
   secret of any honest account, as often as it likes, has at most q queries to H itself, and outputs a bit.

   Theorem (key_bound). |Pr[real : res] - Pr[ideal : res]| <= q * U * eps_k + U * U * eps_k.

   The first term is the adversary hashing an input that contains an honest key; the second is two honest keys
   being equal. This is the classical counterpart of the paper's c_prf U (Q+1)^2 / 2^kappa. *)

require import AllCore List FMap Distr DList DBool StdOrder StdBigop.
import StdOrder.RealOrder.

type key, digest, bits.

type input = [ Sec of key & int | Lab of key | Pub of bits ].

op dkey  : key distr.
op ddig  : digest distr.
op eps_k : real.
op q     : int.
op U     : int.

axiom dkey_ll : is_lossless dkey.
axiom ddig_ll : is_lossless ddig.
axiom dkey_le : forall k, mu1 dkey k <= eps_k.
axiom q_ge0   : 0 <= q.
axiom U_ge0   : 0 <= U.

lemma eps_ge0 : 0%r <= eps_k.
proof. by have := dkey_le witness; smt(ge0_mu). qed.

(* Does the input carry one of the keys in ks? *)
op hit (ks : key list) (x : input) =
  with x = Sec k j => k \in ks
  with x = Lab k   => k \in ks
  with x = Pub b   => false.

(* A fresh key lands in a list of n earlier keys with probability at most n * eps_k. *)
lemma mu_fresh_in (n : int) : 0 <= n =>
  mu (dkey `*` dlist dkey n) (fun (p : key * key list) => p.`1 \in p.`2) <= n%r * eps_k.
proof.
move=> ge0.
rewrite dprodC dmapE /(\o) /= dprod_dlet.
apply (ler_trans (mu (dlet (dlist dkey n) (fun _ => Biased.dbiased (n%r * eps_k))) (pred1 true))).
+ apply mu_dlet_le => xs Hxs /=.
  have -> : dlet dkey (fun (x : key) => dunit (xs, x)) = dmap dkey (fun (x : key) => (xs, x)).
  + by rewrite -dlet_dunit.
  rewrite dmapE /(\o) /= Biased.dbiased1E /= /Biased.clamp.
  have Hsz := supp_dlist_size _ _ _ ge0 Hxs.
  have H1 : mu dkey (mem xs) <= (size xs)%r * eps_k.
  + by apply mu_mem_le_mu1 => x; apply dkey_le.
  smt(mu_bounded eps_ge0).
rewrite dlet_cst; first by apply dlist_ll; apply dkey_ll.
rewrite Biased.dbiased1E /= /Biased.clamp; smt(eps_ge0).
qed.

lemma mu_dlist_nuniq (n : int) : 0 <= n =>
  mu (dlist dkey n) (fun (ks : key list) => !uniq ks) <= (n * n)%r * eps_k.
proof.
elim n => [|n ge0 ih].
+ by rewrite dlist0 // dunitE.
rewrite dlistS // dmapE /(\o) /=.
rewrite (mu_eq _ _ (predU (fun (p : key * key list) => p.`1 \in p.`2) (fun (p : key * key list) => !uniq p.`2))).
+ by move=> [x xs] /=; smt().
rewrite mu_or.
have e2 := dprodEr dkey (dlist dkey n) (fun (ks : key list) => !uniq ks).
have f1 := mu_fresh_in n ge0.
have b2 : weight dkey <= 1%r by smt(mu_bounded).
have g2 : 0%r <= mu (dlist dkey n) (fun (ks : key list) => !uniq ks) by smt(ge0_mu).
have g3 : 0%r <= mu (dkey `*` dlist dkey n) (predI (fun (p : key * key list) => p.`1 \in p.`2) (fun (p : key * key list) => !uniq p.`2)) by smt(ge0_mu).
have m2 : mu (dlist dkey n) (fun (ks : key list) => !uniq ks) * weight dkey <= mu (dlist dkey n) (fun (ks : key list) => !uniq ks) by smt().
smt(eps_ge0).
qed.

(* With distinct keys, the position of a key is determined. *)
lemma nth_inj (ks : key list) (u v : int) :
  uniq ks => 0 <= u < size ks => 0 <= v < size ks => nth witness ks u = nth witness ks v => u = v.
proof.
move=> Hu Hu0 Hv0 Heq.
by rewrite -(index_uniq witness u ks) // -(index_uniq witness v ks) // Heq.
qed.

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

(* One fixed input carries an honest key with probability at most U * eps_k. *)
lemma mu_hit (x : input) : mu (dlist dkey U) (fun (ks : key list) => hit ks x) <= U%r * eps_k.
proof.
case: x => [k j | k | b] /=.
+ have := mu_dlist_has dkey (pred1 k) U U_ge0.
  have -> : has (pred1 k) = fun (ks : key list) => k \in ks by apply fun_ext => ks; rewrite has_pred1.
  move=> h; apply (ler_trans _ _ _ h); apply ler_wpmul2l; [smt(U_ge0) | exact dkey_le].
+ have := mu_dlist_has dkey (pred1 k) U U_ge0.
  have -> : has (pred1 k) = fun (ks : key list) => k \in ks by apply fun_ext => ks; rewrite has_pred1.
  move=> h; apply (ler_trans _ _ _ h); apply ler_wpmul2l; [smt(U_ge0) | exact dkey_le].
by rewrite mu0; smt(eps_ge0 U_ge0).
qed.

lemma hit_nthS (ks : key list) (u j : int) : 0 <= u < size ks => hit ks (Sec (nth witness ks u) j).
proof. by move=> Hu /=; apply mem_nth. qed.

lemma hit_nthL (ks : key list) (u : int) : 0 <= u < size ks => hit ks (Lab (nth witness ks u)).
proof. by move=> Hu /=; apply mem_nth. qed.

module type Oracle = {
  proc o(x : input) : digest
}.

module type KOracle = {
  proc label(u : int) : digest
  proc secret(u : int, j : int) : digest
}.

module type Adv (O : Oracle) (K : KOracle) = {
  proc guess() : bool {O.o, K.label, K.secret}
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

module V = {
  var ks : key list
}.

module RealK : KOracle = {
  proc label(u : int) : digest = {
    var r;
    r <- witness;
    if (0 <= u < U) { r <@ RO.o(Lab (nth witness V.ks u)); }
    return r;
  }

  proc secret(u : int, j : int) : digest = {
    var r;
    r <- witness;
    if (0 <= u < U) { r <@ RO.o(Sec (nth witness V.ks u) j); }
    return r;
  }
}.

(* The ideal function: one table indexed by account and position, nothing to do with keys or H. *)
module R = {
  var m : (int * int option, digest) fmap

  proc init() : unit = { m <- empty; }

  proc o(x : int * int option) : digest = {
    var r;
    r <$ ddig;
    if (x \notin m) { m.[x] <- r; }
    return oget m.[x];
  }
}.

module IdealK : KOracle = {
  proc label(u : int) : digest = {
    var r;
    r <- witness;
    if (0 <= u < U) { r <@ R.o((u, None)); }
    return r;
  }

  proc secret(u : int, j : int) : digest = {
    var r;
    r <- witness;
    if (0 <= u < U) { r <@ R.o((u, Some j)); }
    return r;
  }
}.

module G0 (A : Adv) = {
  proc main() : bool = {
    var b;
    RO.init();
    R.init();
    Log(RO).init();
    V.ks <$ dlist dkey U;
    b <@ A(Log(RO), RealK).guess();
    return b;
  }
}.

module G1 (A : Adv) = {
  proc main() : bool = {
    var b;
    RO.init();
    R.init();
    Log(RO).init();
    V.ks <$ dlist dkey U;
    b <@ A(Log(RO), IdealK).guess();
    return b;
  }
}.

module G2 (A : Adv) = {
  proc main() : bool = {
    var b;
    RO.init();
    R.init();
    Log(RO).init();
    b <@ A(Log(RO), IdealK).guess();
    V.ks <$ dlist dkey U;
    return b;
  }
}.

section.

declare module A <: Adv {-RO, -R, -Log, -V}.

declare axiom A_ll (O <: Oracle {-A}) (K <: KOracle {-A}) :
  islossless O.o => islossless K.label => islossless K.secret => islossless A(O, K).guess.

lemma G0_G1 :
  equiv [G0(A).main ~ G1(A).main : ={glob A} ==>
         !(has (hit V.ks{2}) Log.qs{2} \/ !uniq V.ks{2}) => ={res}].
proof.
proc.
call (_: has (hit V.ks) Log.qs \/ !uniq V.ks,
         ={Log.qs, V.ks} /\ size V.ks{1} = U /\
         (forall (x : input), !hit V.ks{1} x => RO.m{1}.[x] = RO.m{2}.[x]) /\
         (forall (u j : int), 0 <= u < U => RO.m{1}.[Sec (nth witness V.ks{1} u) j] = R.m{2}.[(u, Some j)]) /\
         (forall (u : int), 0 <= u < U => RO.m{1}.[Lab (nth witness V.ks{1} u)] = R.m{2}.[(u, None)])).
+ exact A_ll.
+ proc; sp; if => //; inline *; wp; rnd; auto => />.
  move=> &1 &2 Hnb Hsz Hm Hs Hl _ r _.
  have HS : forall (u j : int), 0 <= u < U => !hit V.ks{2} x{2} => x{2} <> Sec (nth witness V.ks{2} u) j.
  + move=> u j Hu Hnh; apply/negP => Hx; apply Hnh; rewrite Hx; apply hit_nthS; smt().
  have HL : forall (u : int), 0 <= u < U => !hit V.ks{2} x{2} => x{2} <> Lab (nth witness V.ks{2} u).
  + move=> u Hu Hnh; apply/negP => Hx; apply Hnh; rewrite Hx; apply hit_nthL; smt().
  smt(get_setE domE).
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(ddig_ll).
+ by move=> _; proc; inline *; sp; if; auto => />; smt(ddig_ll).
+ proc; sp; if => //; inline *; wp; rnd; auto => />.
  move=> &1 &2 Hnb Hsz Hm Hs Hl Hu0 Hu1 r _.
  have Huq : uniq V.ks{2} by smt().
  have Hinj : forall (u0 : int), 0 <= u0 < U =>
    (nth witness V.ks{2} u0 = nth witness V.ks{2} u{2}) <=> u0 = u{2}.
  + move=> u0 Hu; split => [H | ->] //; apply (nth_inj V.ks{2}); smt().
  have Hh : hit V.ks{2} (Lab (nth witness V.ks{2} u{2})) by apply hit_nthL; smt().
  have Hv : RO.m{1}.[Lab (nth witness V.ks{2} u{2})] = R.m{2}.[(u{2}, None)] by apply Hl; smt().
  smt(get_setE domE).
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(ddig_ll).
+ by move=> _; proc; inline *; sp; if; auto => />; smt(ddig_ll).
+ proc; sp; if => //; inline *; wp; rnd; auto => />.
  move=> &1 &2 Hnb Hsz Hm Hs Hl Hu0 Hu1 r _.
  have Huq : uniq V.ks{2} by smt().
  have Hinj : forall (u0 : int), 0 <= u0 < U =>
    (nth witness V.ks{2} u0 = nth witness V.ks{2} u{2}) <=> u0 = u{2}.
  + move=> u0 Hu; split => [H | ->] //; apply (nth_inj V.ks{2}); smt().
  have Hh : hit V.ks{2} (Sec (nth witness V.ks{2} u{2}) j{2}) by apply hit_nthS; smt().
  have Hv : RO.m{1}.[Sec (nth witness V.ks{2} u{2}) j{2}] = R.m{2}.[(u{2}, Some j{2})] by apply Hs; smt().
  smt(get_setE domE).
+ by move=> &2 _; proc; inline *; sp; if; auto; smt(ddig_ll).
+ by move=> _; proc; inline *; sp; if; auto => />; smt(ddig_ll).
inline *; auto => />.
move=> ks Hks; have Hsz := supp_dlist_size _ _ _ U_ge0 Hks.
split; first by move=> _; rewrite Hsz /=; smt(emptyE).
by move=> _ rL rR AL qsL mL AR qsR mR /#.
qed.


lemma G1_G2 : equiv [G1(A).main ~ G2(A).main : ={glob A} ==> ={res, Log.qs, V.ks}].
proof. by proc; swap{1} 4 1; sim. qed.

lemma G2_has &m : Pr[G2(A).main() @ &m : has (hit V.ks) Log.qs] <= q%r * (U%r * eps_k).
proof.
byphoare => //.
proc.
seq 4 : (size Log.qs <= q) 1%r (q%r * (U%r * eps_k)) 0%r 0%r => //.
+ rnd. skip => /> &hr Hsz.
  apply (ler_trans ((size Log.qs{hr})%r * (U%r * eps_k))).
  + apply (mu_has_leM (fun (ks : key list) (x : input) => hit ks x)) => x _ /=.
    exact (mu_hit x).
  smt(eps_ge0 U_ge0).
+ move=> _; smt(eps_ge0 U_ge0 q_ge0).
hoare.
call (_: size Log.qs <= q).
+ by proc; inline *; sp; if; auto => /> /#.
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; sp; if; auto.
by inline *; auto => />; smt(q_ge0).
qed.

lemma G2_nuniq &m : Pr[G2(A).main() @ &m : !uniq V.ks] <= (U * U)%r * eps_k.
proof.
byphoare => //.
proc.
seq 4 : true 1%r ((U * U)%r * eps_k) 0%r 0%r => //.
+ rnd. skip => />.
  exact (mu_dlist_nuniq U U_ge0).
+ move=> _; smt(eps_ge0 U_ge0).
qed.

lemma key_bound &m :
  `|Pr[G0(A).main() @ &m : res] - Pr[G1(A).main() @ &m : res]| <=
  q%r * U%r * eps_k + (U * U)%r * eps_k.
proof.
pose bad := Pr[G1(A).main() @ &m : has (hit V.ks) Log.qs \/ !uniq V.ks].
have hb : bad <= q%r * U%r * eps_k + (U * U)%r * eps_k.
+ have -> : bad = Pr[G2(A).main() @ &m : has (hit V.ks) Log.qs \/ !uniq V.ks].
  + by rewrite /bad; byequiv G1_G2.
  have := G2_has &m; have := G2_nuniq &m.
  rewrite Pr[mu_or]; smt(mu_bounded).
have h1 : Pr[G0(A).main() @ &m : res] <= Pr[G1(A).main() @ &m : res] + bad.
+ have : Pr[G0(A).main() @ &m : res] <= Pr[G1(A).main() @ &m : res \/ (has (hit V.ks) Log.qs \/ !uniq V.ks)].
  + by byequiv G0_G1 => /#.
  rewrite Pr[mu_or]; smt(mu_bounded).
have h2 : Pr[G1(A).main() @ &m : res] <= Pr[G0(A).main() @ &m : res] + bad.
+ have : Pr[G1(A).main() @ &m : res /\ !(has (hit V.ks) Log.qs \/ !uniq V.ks)] <= Pr[G0(A).main() @ &m : res].
  + byequiv (_: ={glob A} ==> (!(has (hit V.ks{1}) Log.qs{1} \/ !uniq V.ks{1}) => ={res})) => //; last by smt().
    by symmetry; conseq G0_G1 => /#.
  move=> h; rewrite Pr[mu_split (has (hit V.ks) Log.qs \/ !uniq V.ks)].
  have : Pr[G1(A).main() @ &m : res /\ (has (hit V.ks) Log.qs \/ !uniq V.ks)] <= bad.
  + rewrite /bad; byequiv (_: ={glob A} ==> ={res, V.ks, Log.qs}) => //; first by sim.
    smt().
  smt().
qed.

end section.
