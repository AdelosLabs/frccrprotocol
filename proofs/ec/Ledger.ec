(* FR-CCR: the ledger rules over Exposure.ec's game, machine-checked in EasyCrypt (classical random oracle model).

   Setting. The adversary runs the ledger. It builds every block (one event per slot), sees every honest emission,
   rewrites any slot that is not final, and decides when slots become final. Events are
     Com j c       a commitment c for attempt j (at most K in all, junk included);
     Cls j         attempt j closes (the program closes it by slot time; the adversary decides when that slot is
                   built, and may build it on a fork and drop it again);
     Rev j a s     a reveal of action a for attempt j with secret s (at most R in all).
   The honest side is a stateless wallet with two moves:
     request(j, a) the owner commits to a for open attempt j (Exposure.ec's own; any number of requests, devices
                   and re-commits after forks);
     wallet(j)     Rule D: the secret of attempt j is released only once the finalized view shows j closed.
   The judgment reads the finalized chain only. A commitment counts if it comes before its attempt's first
   close; a reveal is valid if it comes after that close, its secret opens the attempt's head, and its commitment
   counted; the first valid reveal of an attempt executes and the attempt dies.

   Theorem (ledger_bound). For every adversary, the probability that the finalized chain executes an action the
   owner never requested is at most Exposure.ec's bound, P * q * eps_s + (q + 2R) * (K + 1) * eps_d.
   Lemma (exec_once). An attempt executes at most one action.

   The step is exact: a ledger forgery is a win of Exposure.ec's game played by the ledger itself (BL below), with
   finality and Rule D giving the two premises that game needs. A commitment that counts on the final chain was posted
   while its attempt was still open (otherwise the close was already final and precedes it), and every secret the
   wallet releases belongs to an attempt whose close can no longer be undone. A reveal checked before its close is
   final (E_pre) is a win there too. Finality is taken as perfect and the wallet's view of it as honest: the
   paper's eps_fin and eps_rpc. The head is checked against the registered value here; Protocol.ec replaces that
   lookup with the Merkle path. *)

require import AllCore List FSet FMap Distr.
require import Exposure.

type ev = [Com of int & digest | Cls of int | Rev of int & action & secret].

op is_rev (e : ev) = with e = Com _ _ => false with e = Cls _ => false with e = Rev _ _ _ => true.

(* Index helpers. *)
lemma index_take (x : 'a) (l : 'a list) (n : int) : index x (take n l) <= index x l.
proof.
elim: l n => [| y l ih] n /=; first smt().
case: (n <= 0) => hn /=; first smt(index_ge0).
by rewrite !index_cons; case: (x = y) => //= _; smt().
qed.

lemma index_take_mem (x : 'a) (l : 'a list) (n : int) : x \in take n l => index x (take n l) = index x l.
proof.
elim: l n => [| y l ih] n /=; first done.
case: (n <= 0) => hn //=.
rewrite !index_cons; case: (x = y) => //= Hxy Hm.
by rewrite (ih (n - 1)).
qed.

lemma index_rcons_mem (x y : 'a) (l : 'a list) : x \in l => index x (l ++ [y]) = index x l.
proof. by move=> Hm; rewrite index_cat Hm. qed.

lemma index_rcons_nmem (x y : 'a) (l : 'a list) : !(x \in l) => size l <= index x (l ++ [y]).
proof. by move=> Hm; rewrite index_cat Hm /=; smt(index_ge0). qed.

lemma count_take (p : 'a -> bool) (l : 'a list) (n : int) : count p (take n l) <= count p l.
proof. by rewrite -{2}(cat_take_drop n l) count_cat; smt(count_ge0). qed.

lemma take_rcons_fin (l : 'a list) (y : 'a) (f : int) : f <= size l => take f (l ++ [y]) = take f l.
proof.
move=> Hf; rewrite take_cat; case: (f < size l) => // Hn.
have -> : f = size l by smt().
by rewrite take_size; smt(take0 cats0).
qed.

(* The judgment on the final chain fc, with the oracle table m and the owner's points own. *)
op valid (fc : ev list) (m : (input, digest) fmap) (own : (int * tag, digest) fmap) (k : int) =
  match nth witness fc k with
  | Com _ _ => false
  | Cls _ => false
  | Rev j a s =>
      0 <= k < size fc /\ index (Cls j) fc < k /\
      (j, Hd) \in own /\ own.[(j, Hd)] = m.[(s, (j, Hd))] /\ (s, (j, Ac a)) \in m /\
      index (Com j (oget m.[(s, (j, Ac a))])) fc < index (Cls j) fc
  end.

op rj (e : ev) = with e = Com j _ => j with e = Cls j => j with e = Rev j _ _ => j.
op ra (e : ev) = with e = Com _ _ => witness with e = Cls _ => witness with e = Rev _ a _ => a.
op rs (e : ev) = with e = Com _ _ => witness with e = Cls _ => witness with e = Rev _ _ s => s.
op rc (e : ev) = with e = Com _ c => c with e = Cls _ => witness with e = Rev _ _ _ => witness.
op is_cls (e : ev) = with e = Com _ _ => false with e = Cls _ => true with e = Rev _ _ _ => false.

(* The first valid reveal of an attempt executes. *)
op execd (fc : ev list) m own (k : int) =
  valid fc m own k /\ forall k', 0 <= k' < k => valid fc m own k' => rj (nth witness fc k') <> rj (nth witness fc k).

(* A forgery: an executed action that is none of the owner's actions for its attempt. *)
op forged (fc : ev list) m (own : (int * tag, digest) fmap) =
  exists k, execd fc m own k /\ (rj (nth witness fc k), Ac (ra (nth witness fc k))) \notin own.

lemma exec_once (fc : ev list) m own (k1 k2 : int) :
  execd fc m own k1 => execd fc m own k2 => rj (nth witness fc k1) = rj (nth witness fc k2) => k1 = k2.
proof.
rewrite /execd => -[Hv1 H1] [Hv2 H2] Hj.
have Hr1 : 0 <= k1 by move: Hv1; rewrite /valid; case: (nth witness fc k1) => /#.
have Hr2 : 0 <= k2 by move: Hv2; rewrite /valid; case: (nth witness fc k2) => /#.
case: (k1 < k2) => Hl; first by have := H2 k1 _ Hv1; [smt() | rewrite Hj].
case: (k2 < k1) => Hg; first by have := H1 k2 _ Hv2; [smt() | rewrite Hj].
smt().
qed.

module type LO = {
  proc o(x : input) : digest
  proc hd(j : int) : digest
  proc request(j : int, a : action) : digest
  proc post(e : ev) : unit
  proc fork(k : int) : unit
  proc finalize(k : int) : unit
  proc wallet(j : int) : secret
}.

module type LAdv (L : LO) = {
  proc run() : unit
}.

(* The ledger: the canonical chain, its finalized prefix, the attempts whose secret the wallet released, and the
   adversary's two budgets. *)
module LS = {
  var ch  : ev list
  var fin : int
  var rel : int list
  var nc  : int
  var nr  : int
}.

module LOr (O : AO) : LO = {
  proc o(x : input) : digest = { var r; r <@ O.o(x); return r; }
  proc hd(j : int) : digest = { var r; r <@ O.hd(j); return r; }
  proc request(j : int, a : action) : digest = { var r; r <@ O.own(j, a); return r; }

  proc post(e : ev) : unit = {
    if (is_rev e) {
      if (LS.nr < R) { LS.nr <- LS.nr + 1; LS.ch <- LS.ch ++ [e]; }
    } else {
      if (is_cls e) {
        LS.ch <- LS.ch ++ [e];
      } else {
        if (LS.nc < K) {
          LS.nc <- LS.nc + 1;
          LS.ch <- LS.ch ++ [e];
          (* seen by Exposure.ec's game as a planted commitment, while its attempt is open *)
          if (!(rj e \in LS.rel)) { O.put(rj e, rc e); }
        }
      }
    }
  }

  proc fork(k : int) : unit = { if (LS.fin <= k <= size LS.ch) { LS.ch <- take k LS.ch; } }

  proc finalize(k : int) : unit = { if (LS.fin <= k <= size LS.ch) { LS.fin <- k; } }

  (* Rule D. *)
  proc wallet(j : int) : secret = {
    var s;
    s <- witness;
    if (0 <= j < P /\ Cls j \in take LS.fin LS.ch /\ !(j \in LS.rel)) {
      s <@ O.close(j);
      LS.rel <- j :: LS.rel;
    }
    return s;
  }
}.

(* The ledger run as an adversary of Exposure.ec: after the ledger stops, every attempt closes and every reveal of
   the finalized chain is checked. *)
module BL (A : LAdv) (O : AO) = {
  proc run() : unit = {
    var i, k, s, fc, e;
    LS.ch <- []; LS.fin <- 0; LS.rel <- []; LS.nc <- 0; LS.nr <- 0;
    A(LOr(O)).run();
    i <- 0;
    while (i < P) { s <@ O.close(i); i <- i + 1; }
    fc <- take LS.fin LS.ch;
    k <- 0;
    while (k < size fc) {
      e <- nth witness fc k;
      if (is_rev e) { O.fin(rj e, ra e, rs e); }
      k <- k + 1;
    }
  }
}.

lemma take_succ (l : 'a list) (k : int) : 0 <= k < size l => take (k + 1) l = take k l ++ [nth witness l k].
proof.
elim: l k => [| y l ih] k /=; first smt().
move=> Hk; case: (k = 0) => [-> /= | Hk0]; first by rewrite take0.
have -> /= : !(k + 1 <= 0) by smt().
have -> /= : !(k <= 0) by smt().
have Hi := ih (k - 1) _; first smt().
by move: Hi; rewrite (_ : k - 1 + 1 = k) 1:/#.
qed.

(* valid at k reads the table only at the reveal's two points. *)
lemma valid_grow (fc : ev list) (m m' : (input, digest) fmap) own (k : int) :
  (forall x, x \in m => m'.[x] = m.[x]) =>
  (match nth witness fc k with
   | Com _ _ => true | Cls _ => true
   | Rev j a s => (s, (j, Hd)) \in m /\ (s, (j, Ac a)) \in m end) =>
  valid fc m' own k = valid fc m own k.
proof.
rewrite /valid => Hg; case: (nth witness fc k) => // j a s [H1 H2].
have E1 := Hg _ H1; have E2 := Hg _ H2.
have D2 : ((s, (j, Ac a)) \in m') = ((s, (j, Ac a)) \in m) by rewrite !domE E2.
smt().
qed.

(* Commitments posted while their attempt is open are Exposure.ec's planted commitments. *)
op coms_ok (ch : ev list) (coms : (int * digest) list) =
  forall i j c, 0 <= i < size ch => nth witness ch i = Com j c => 0 <= j < P => i < index (Cls j) ch => (j, c) \in coms.

lemma coms_ok_take (ch : ev list) coms (n : int) : 0 <= n => coms_ok ch coms => coms_ok (take n ch) coms.
proof.
move=> Hn Hc i j c Hi Hnth Hj Hix.
have Hin : i < n by move: Hi; rewrite size_take //; smt().
apply (Hc i j c); first by move: Hi; rewrite size_take //; smt().
+ by rewrite -(nth_take witness n) // Hnth.
+ done.
by have := index_take (Cls j) ch n; smt().
qed.

lemma coms_ok_rcons (ch : ev list) coms coms' (e : ev) :
  coms_ok ch coms => (forall x, x \in coms => x \in coms') =>
  (forall j c, e = Com j c => 0 <= j < P => !(Cls j \in ch) => (j, c) \in coms') =>
  coms_ok (ch ++ [e]) coms'.
proof.
move=> Hc Hsub He i j c Hi Hnth Hj Hix.
have Hsz : size (ch ++ [e]) = size ch + 1 by rewrite size_cat.
case: (i < size ch) => Hlt.
+ apply Hsub; apply (Hc i j c); first smt().
  + by move: Hnth; rewrite nth_cat Hlt.
  + done.
  case: (Cls j \in ch) => Hm; first by move: Hix; rewrite index_cat Hm.
  by rewrite -index_mem in Hm; smt(index_size).
have Hie : i = size ch by smt().
move: Hnth; rewrite nth_cat Hie /= => Hnth.
apply (He j c) => //.
apply/negP => Hm; move: Hix; rewrite index_cat Hm /= Hie; smt(index_mem).
qed.

lemma rev_eta (e : ev) : is_rev e => e = Rev (rj e) (ra e) (rs e).
proof. by case: e. qed.

op keys (fc : ev list) (m : (input, digest) fmap) (k' : int) =
  match nth witness fc k' with
  | Com _ _ => true | Cls _ => true
  | Rev j a s => 0 <= j < P => (s, (j, Hd)) \in m /\ (s, (j, Ac a)) \in m
  end.

op unreq (fc : ev list) (own : (int * tag, digest) fmap) (k' : int) =
  (rj (nth witness fc k'), Ac (ra (nth witness fc k'))) \notin own.

(* One reveal of the judgment: the two oracle points are filled, and a valid unrequested reveal is Exposure.ec's
   win condition for that check. *)
lemma step_rev (fc : ev list) (m : (input, digest) fmap) (own : (int * tag, digest) fmap) coms (win : bool)
               (k j : int) (a : action) (s : secret) (r1 r2 : digest) :
  nth witness fc k = Rev j a s => 0 <= k < size fc => coms_ok fc coms =>
  (forall (t : int * tag), t \in own => 0 <= t.`1 < P) =>
  (forall k', 0 <= k' < k => keys fc m k') =>
  (forall k', 0 <= k' < k => valid fc m own k' => unreq fc own k' => win) =>
  let m1 = if (s, (j, Hd)) \in m then m else m.[(s, (j, Hd)) <- r1] in
  let m2 = if (s, (j, Ac a)) \in m1 then m1 else m1.[(s, (j, Ac a)) <- r2] in
  (forall k', 0 <= k' < k + 1 => keys fc m2 k') /\
  (forall k', 0 <= k' < k + 1 => valid fc m2 own k' => unreq fc own k' =>
     win \/ (own.[(j, Hd)] = Some (oget m1.[(s, (j, Hd))]) /\ (j, Ac a) \notin own /\
             (j, oget m2.[(s, (j, Ac a))]) \in coms)).
proof.
move=> Hk Hkr Hc Ho Hkeys Hwin m1 m2.
have G1 : forall x, x \in m => m1.[x] = m.[x] by move=> x Hx; rewrite /m1; case: ((s, (j, Hd)) \in m) => // Hn; rewrite get_setE; smt().
have G2 : forall x, x \in m1 => m2.[x] = m1.[x] by move=> x Hx; rewrite /m2; case: ((s, (j, Ac a)) \in m1) => // Hn; rewrite get_setE; smt().
have D1 : forall x, x \in m => x \in m1 by move=> x Hx; rewrite domE G1 // -domE.
have D2 : forall x, x \in m1 => x \in m2 by move=> x Hx; rewrite domE G2 // -domE.
have Ih : (s, (j, Hd)) \in m1 by rewrite /m1; case: ((s, (j, Hd)) \in m) => //; rewrite mem_set.
have Ia : (s, (j, Ac a)) \in m2 by rewrite /m2; case: ((s, (j, Ac a)) \in m1) => //; rewrite mem_set.
have G : forall x, x \in m => m2.[x] = m.[x] by move=> x Hx; rewrite G2 ?D1 // G1.
split.
+ move=> k' Hk'; case: (k' = k) => [-> | Hne].
  + by rewrite /keys Hk /= => _; split; [exact (D2 _ Ih) | exact Ia].
  have := Hkeys k' _; first smt().
  rewrite /keys; case: (nth witness fc k') => // j' a' s' H Hr; have [H1 H2] := H Hr.
  by split; [apply D2; apply D1 | apply D2; apply D1].
move=> k' Hk' Hv Hu; case: (k' = k) => [Heq | Hne].
+ right; move: Hv Hu; rewrite /valid /unreq Heq Hk /= => -[_ [_ [Hjo [Hhd [_ Hci]]]]] Hna.
  have Hj : 0 <= j < P by have := Ho _ Hjo.
  have Ehd : m2.[(s, (j, Hd))] = m1.[(s, (j, Hd))] by apply G2.
  split; first by rewrite Hhd Ehd; move: Ih; rewrite domE; case: (m1.[(s, (j, Hd))]).
  split; first done.
  pose c := oget m2.[(s, (j, Ac a))].
  have Hin : Com j c \in fc by rewrite -index_mem; smt(index_size).
  apply (Hc (index (Com j c) fc) j c); [by rewrite index_ge0 /= index_mem | by rewrite nth_index | done | done].
left; apply (Hwin k'); first smt().
+ have Hkk : 0 <= k' < k by smt().
  move: Hv; have := Hkeys k' Hkk; rewrite /keys /valid.
  case: (nth witness fc k') => // j' a' s' Hkey [Hr [Hcl [Hjo [Hhd [Hia Hci]]]]].
  have Hj : 0 <= j' < P by have := Ho _ Hjo.
  move: Hkey => /= Hkey; have [K1 K2] := Hkey Hj.
  have E1 := G _ K1; have E2 := G _ K2.
  smt().
done.
qed.

lemma put_spec (j0 : int) (c0 : digest) (cs : (int * digest) list) :
  hoare [O0(S.RO).put : j = j0 /\ c = c0 /\ V.coms = cs ==>
         V.coms = if 0 <= j0 < P /\ !(j0 \in V.cl) /\ size cs < K then (j0, c0) :: cs else cs].
proof. by proc; auto => /> /#. qed.

lemma close_spec (j0 : int) (cl0 : int list) :
  hoare [O0(S.RO).close : j = j0 /\ V.cl = cl0 /\ 0 <= j0 < P /\ !(j0 \in cl0) ==> V.cl = j0 :: cl0].
proof. by proc; sp; rcondt 1; [auto => /> /# | inline *; auto => />]. qed.

lemma com_eta (e : ev) : !is_rev e => !is_cls e => e = Com (rj e) (rc e).
proof. by case: e. qed.

section.

declare module A <: LAdv {-S.RO, -S.LRO, -S.FRO, -H, -HI, -Log, -V, -LS}.

declare axiom A_ll (L <: LO {-A}) :
  islossless L.o => islossless L.hd => islossless L.request => islossless L.post => islossless L.fork =>
  islossless L.finalize => islossless L.wallet => islossless A(L).run.

lemma BL_ll (O <: AO {-BL(A)}) :
  islossless O.o => islossless O.hd => islossless O.own => islossless O.put => islossless O.close =>
  islossless O.fin => islossless BL(A, O).run.
proof.
move=> Ho Hh Hw Hp Hc Hf; proc.
while (true) (size fc - k); first by move=> z; wp; sp; if; [call Hf; auto => /# | auto => /#].
wp; while (true) (P - i); first by move=> z; wp; call Hc; auto => /#.
wp; call (A_ll (LOr(O)) _ _ _ _ _ _ _).
+ by proc; call Ho.
+ by proc; call Hh.
+ by proc; call Hw.
+ by proc; if; [auto | if; [auto | if; [sp; if; [call Hp | ] | ]]]; auto.
+ by proc; auto.
+ by proc; auto.
+ by proc; sp; if; [wp; call Hc | ]; auto.
by auto => /#.
qed.

(* The ledger run keeps Exposure.ec's premises: released attempts are exactly the closed ones and their close
   is final; planted commitments cover every commitment posted before its attempt's close; budgets hold. *)
lemma BL_forged : hoare [S.MainD(D0(BL(A)), S.RO).distinguish : true ==> forged (take LS.fin LS.ch) H.m V.own => res].
proof.
proc; inline D0(BL(A), S.RO).distinguish BL(A, O0(S.RO)).run; wp.
while (fc = take LS.fin LS.ch /\ 0 <= k <= size fc /\
       V.nf = count is_rev (take k fc) /\ count is_rev fc <= R /\
       (forall (j : int), 0 <= j < P => j \in V.cl) /\
       (forall (t : int * tag), t \in V.own => 0 <= t.`1 < P) /\
       coms_ok fc V.coms /\
       (forall (k' : int), 0 <= k' < k => keys fc H.m k') /\
       (forall (k' : int), 0 <= k' < k => valid fc H.m V.own k' => unreq fc V.own k' => V.win)).
+ sp; if.
  + inline O0(S.RO).fin; sp; rcondt 1.
    + skip => &hr /> Hk0 _ HR _ _ _ _ _ Hlt Hrev.
      pose l := take LS.fin{hr} LS.ch{hr}.
      have Hs := take_succ l k{hr} _; first smt().
      have := count_take is_rev l (k{hr} + 1); rewrite Hs count_cat /= Hrev /b2i /=; smt().
    sp; if.
    + inline *; wp; rnd; wp; rnd; wp; skip => &hr [[nf] [#] Hnf Hj Ha Hs He Hfc Hk0 Hkf Hnfc HR Hcl Ho Hc Hkeys Hwin Hlt Hrev] Hjc.
      have Hev : nth witness fc{hr} k{hr} = Rev j{hr} a{hr} s1{hr} by rewrite -He Hj Ha Hs; exact (rev_eta _ Hrev).
      have Hn1 : V.nf{hr} = count is_rev (take (k{hr} + 1) fc{hr}).
      + by rewrite Hnf Hnfc (take_succ fc{hr} k{hr}) 1:/# count_cat Hev /= /b2i.
      have HS := step_rev fc{hr} H.m{hr} V.own{hr} V.coms{hr} V.win{hr} k{hr} j{hr} a{hr} s1{hr}.
      have Hk1 : 0 <= k{hr} + 1 <= size fc{hr} by smt().
      have Hkr : 0 <= k{hr} < size fc{hr} by smt().
      move=> /= r1 _; case: ((s1{hr}, (j{hr}, Hd)) \in H.m{hr}) => H0 /=.
      + move=> r2 _; have := HS r1 r2 Hev Hkr Hc Ho Hkeys Hwin; rewrite /= H0 /=.
        case: ((s1{hr}, (j{hr}, Ac a{hr})) \in H.m{hr}) => H1 /=; smt().
      move=> r2 _; have := HS r1 r2 Hev Hkr Hc Ho Hkeys Hwin; rewrite /= H0 /=.
      case: ((s1{hr}, (j{hr}, Ac a{hr})) \in H.m{hr}.[(s1{hr}, (j{hr}, Hd)) <- r1]) => H1 /=; smt().
    wp; skip => &hr [[nf] [#] Hnf Hj Ha Hs He Hfc Hk0 Hkf Hnfc HR Hcl Ho Hc Hkeys Hwin Hlt Hrev] Hjc.
    have Hev : nth witness fc{hr} k{hr} = Rev j{hr} a{hr} s1{hr} by rewrite -He Hj Ha Hs; exact (rev_eta _ Hrev).
    have Hn1 : V.nf{hr} = count is_rev (take (k{hr} + 1) fc{hr}).
    + by rewrite Hnf Hnfc (take_succ fc{hr} k{hr}) 1:/# count_cat Hev /= /b2i.
    have Hjr : !(0 <= j{hr} < P) by smt().
    do! split => //; 1,2: smt().
    + move=> k' Hk'; case: (k' = k{hr}) => [-> | Hne]; first by rewrite /keys Hev /= => /#.
      by apply Hkeys; smt().
    move=> k' Hk'; case: (k' = k{hr}) => [-> | Hne].
    + by rewrite /valid Hev /= => -[_ [_ [Hjo _]]]; have := Ho _ Hjo; smt().
    by apply Hwin; smt().
  wp; skip => &hr [[#] He Hfc Hk0 Hkf Hnfc HR Hcl Ho Hc Hkeys Hwin Hlt] Hrev.
  have Hev : nth witness fc{hr} k{hr} = e{hr} by rewrite He.
  have Hn1 : V.nf{hr} = count is_rev (take (k{hr} + 1) fc{hr}).
  + by rewrite Hnfc (take_succ fc{hr} k{hr}) 1:/# count_cat Hev /= /b2i Hrev.
  do! split => //; 1,2: smt().
  + move=> k' Hk'; case: (k' = k{hr}) => [-> | Hne]; first by rewrite /keys Hev; move: Hrev; case: (e{hr}).
    by apply Hkeys; smt().
  move=> k' Hk'; case: (k' = k{hr}) => [-> | Hne].
  + by rewrite /valid Hev; move: Hrev; case: (e{hr}).
  by apply Hwin; smt().
wp.
while ((forall (j : int), 0 <= j < i0 => j \in V.cl) /\ 0 <= i0 /\
       0 <= LS.fin <= size LS.ch /\ coms_ok LS.ch V.coms /\ count is_rev LS.ch <= R /\ V.nf = 0 /\
       (forall (t : int * tag), t \in V.own => 0 <= t.`1 < P)).
+ by inline *; sp; if; auto => />; smt(mem_set).
wp; call (_: V.cl = LS.rel /\ 0 <= LS.fin <= size LS.ch /\
             (forall (j : int), j \in LS.rel => Cls j \in take LS.fin LS.ch) /\
             coms_ok LS.ch V.coms /\ size V.coms <= LS.nc <= K /\ count is_rev LS.ch <= LS.nr <= R /\ V.nf = 0 /\
             (forall (t : int * tag), t \in V.own => 0 <= t.`1 < P)).
+ by proc; inline *; sp; if; auto.
+ by proc; inline *; auto.
+ by proc; inline *; sp; if; auto => />; smt(mem_set).
+ proc; if.
  + if; last by auto.
    auto => &hr [[[#] Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho] Hrev] Hlt.
    have Hnc' : forall (j : int) (c : digest), e{hr} = Com j c => false by move=> j c He; move: Hrev; rewrite He.
    move=> /=; rewrite size_cat /= take_rcons_fin // count_cat /= Hrev /b2i /=.
    have Hco : coms_ok (LS.ch{hr} ++ [e{hr}]) V.coms{hr} by apply (coms_ok_rcons _ V.coms{hr}) => // j c /Hnc'.
    do! split => //; smt().
  if.
  + auto => &hr [[[#] Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho] Hrev] Hcls.
    have Hnc' : forall (j : int) (c : digest), e{hr} = Com j c => false by move=> j c He; move: Hcls; rewrite He.
    have Hnr' : !is_rev e{hr} by exact Hrev.
    move=> /=; rewrite size_cat /= take_rcons_fin // count_cat /= Hnr' /b2i /=.
    have Hco : coms_ok (LS.ch{hr} ++ [e{hr}]) V.coms{hr} by apply (coms_ok_rcons _ V.coms{hr}) => // j c /Hnc'.
    do! split => //; smt().
  if; last by auto.
  sp 2; if.
  + ecall (put_spec (rj e) (rc e) V.coms); auto.
    move=> &hr [[ch nc [#] Hnc Hch Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho Hrev Hcls Hlt] Hnrel] cs Hcs'.
    have He := com_eta _ Hrev Hcls.
    have Hg : 0 <= rj e{hr} < P => cs = (rj e{hr}, rc e{hr}) :: V.coms{hr} by rewrite Hcs' Hcl Hnrel /= => -> /#.
    have Hsub : forall x, x \in V.coms{hr} => x \in cs by move=> x Hx; rewrite Hcs'; smt().
    have Hco : coms_ok (ch ++ [e{hr}]) cs.
    + apply (coms_ok_rcons _ V.coms{hr}) => // j c Hjc Hj _.
      have [-> ->] : j = rj e{hr} /\ c = rc e{hr} by rewrite Hjc.
      have Hj' : 0 <= rj e{hr} < P by rewrite Hjc.
      by rewrite (Hg Hj').
    have Hsz : size cs <= size V.coms{hr} + 1 by rewrite Hcs'; smt().
    rewrite Hch Hnc size_cat /= take_rcons_fin // count_cat /= Hrev /b2i /=.
    do! split => //; smt().
  auto => &hr [[ch nc [#] Hnc Hch Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho Hrev Hcls Hlt] Hin].
  have He := com_eta _ Hrev Hcls.
  have Hcm : Cls (rj e{hr}) \in ch by apply (mem_take LS.fin{hr}); apply Hrel; smt().
  have Hco : coms_ok (ch ++ [e{hr}]) V.coms{hr}.
  + apply (coms_ok_rcons _ V.coms{hr}) => // j c Hjc _ Hn.
    have Hj : j = rj e{hr} by rewrite Hjc.
    by move: Hn; rewrite Hj Hcm.
  rewrite Hch Hnc size_cat /= take_rcons_fin // count_cat /= Hrev /b2i /=.
  do! split => //; smt().
+ proc; if; last by auto.
  auto => &hr [[#] Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho] [Hk1 Hk2].
  have Hsz : size (take k{hr} LS.ch{hr}) = k{hr} by rewrite size_take; smt().
  have Ht : take LS.fin{hr} (take k{hr} LS.ch{hr}) = take LS.fin{hr} LS.ch{hr} by rewrite take_take Hk1.
  have Hco := coms_ok_take LS.ch{hr} V.coms{hr} k{hr} _ Hc; first smt().
  have Hct := count_take is_rev LS.ch{hr} k{hr}.
  move=> /=; rewrite Hsz Ht; do! split => //; smt().
+ proc; if; last by auto.
  auto => &hr [[#] Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho] [Hk1 Hk2].
  do! split => //; 1: smt().
  move=> j Hj; have := Hrel j Hj.
  have Ht : take LS.fin{hr} (take k{hr} LS.ch{hr}) = take LS.fin{hr} LS.ch{hr} by rewrite take_take Hk1.
  by rewrite -Ht; apply mem_take.
+ proc; sp; if; last by auto.
  wp; ecall (close_spec j V.cl); auto => &hr [[#] Hs Hcl Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Hnf Ho] [#] Hj0 HjP Hcm Hnr'.
  split; first smt().
  move=> _ cl' ->; do! split => //; smt().
inline *; wp.
while (0 <= i <= P /\ (forall (t : int * tag), t \in V.own => 0 <= t.`1 < i) /\ V.cl = [] /\ V.coms = [] /\ V.nf = 0).
+ by auto => />; smt(mem_set).
auto => />; split; first smt(P_ge0 mem_empty).
move=> own i Hi Hi0 HiP Ho.
have Hc0 : coms_ok [] [<:int * digest>] by move=> i' j c; smt().
split; first by do! split => //; [exact K_ge0 | exact R_ge0 | smt()].
move=> _ _ _ _ ch fin nc nr rel m coms own0 Hf0 Hfs Hrel Hc Hcs Hnk Hcr Hnr Ho0.
split; first smt().
move=> cl0 i0 Hi0' Hcl0 Hi00 HcR.
have Hcs' := coms_ok_take ch coms fin Hf0 Hc.
have Hct := count_take is_rev ch fin.
split; first by do! split => //; smt(size_ge0 take0).
move=> m0 win k Hk Hk0 Hkf _ _ _ _ Hwin k0 Hv _ Hu.
have Hkr : 0 <= k0 < size (take fin ch) by move: Hv; rewrite /valid; case: (nth witness (take fin ch) k0) => /#.
by apply (Hwin k0) => //; smt().
qed.

(* The ledger theorem: the finalized chain executes an unrequested action with at most Exposure.ec's probability. *)
lemma ledger_bound &m :
  Pr[S.MainD(D0(BL(A)), S.RO).distinguish() @ &m : forged (take LS.fin LS.ch) H.m V.own]
  <= P%r * (q%r * eps_s) + (q + 2 * R)%r * ((K + 1)%r * eps_d).
proof.
have h : Pr[S.MainD(D0(BL(A)), S.RO).distinguish() @ &m : forged (take LS.fin LS.ch) H.m V.own]
      <= Pr[S.MainD(D0(BL(A)), S.RO).distinguish() @ &m : res].
+ byequiv (_: ={glob A, glob V, glob LS, H.m, Log.qs, S.RO.m, HI.bad2, HI.cnt} ==>
              ={res, glob LS, H.m, V.own} /\ (forged (take LS.fin{1} LS.ch{1}) H.m{1} V.own{1} => res{1})) => //.
  + by conseq (_: ={glob A, glob V, glob LS, H.m, Log.qs, S.RO.m, HI.bad2, HI.cnt} ==> ={res, glob LS, H.m, V.own})
       BL_forged _ => //; sim.
have := win_bound (BL(A)) BL_ll &m.
smt().
qed.

end section.
