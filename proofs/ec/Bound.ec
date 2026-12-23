(* FR-CCR: what the guard counts for an outcome-bound action (A4 part 1, continued), machine-checked in EasyCrypt.

   Setting. crates/frccr-core/src/guard.rs `walk` counts the lamports an action can take out of the account, and the
   window is charged that count. This file mirrors `walk` on the actions the decoder accepts and proves the count is
   never below what really leaves.

   Grammar (Action::decode, crates/frccr-core/src/lib.rs, refusals tested in `guard_kinds_round_trip_and_are_restricted`):
   a Bound is top level only. Its inner action is a leaf, a batch of leaves, or Solo of one of those: never a Rotate,
   never another Bound, directly or under its Solo, and a batch holds no Bound, Solo or batch. So the shapes are

     top  = Bare of leaf list | Bound of expectations & leaf list

   (a single leaf is a one-item list; Solo only adds a check on the transaction and `walk` passes through it, so it
   is not a separate shape here). `walk`'s `bound` argument is therefore only ever set by the one Bound at the top,
   which is why `bound_out` and the nested walk agree: there is no inner Bound to override it.

   What leaves the account. The account is owned by FR-CCR, so its lamports fall only by FR-CCR's own payments:
   Transfer and Tip pay their amounts, an Invoke pays nothing in lamports (the runtime lets only an account's owner
   debit it). An Invoke can move wrapped SOL the account holds; under the precise rule (guard::snapshot / after,
   HoldVeto.ec CallIn) it runs inside the policy only under a top-level Bound, and `after` reverts it unless the drop
   in every controlled wrapped SOL account stays within the `native` allowance `w`, which `walk` adds to the bound.
   Without a call no token moves (FR-CCR pays only lamports itself).

   Theorems.
   (parity)  bound_out reads the first lamport expectation on the account, and only its min. Every expectation is
             checked after the run (execute in both programs), so the real change d is at least every min: the real
             drop is at most the first's, and counting the first never undercounts.
   (sound)   For a Bound executed now (calls cleared, or no calls), the lamports paid plus the wrapped SOL spent is at
             most outflow; for a Bare action executed now (no calls, which `walk` marks never under a policy), the
             lamports paid are at most outflow. *)

require import AllCore List.

type leaf = [ LTransfer of int | LTip of int | LInvoke | LOther ].

(* one expectation: is it on the account's own lamports, and its min *)
type exp = { onvault : bool; mn : int }.

type top = [ Bare of leaf list | Bnd of exp list & leaf list ].

op sumz (xs : int list) : int = foldr (fun x s => x + s) 0 xs.

(* the leaves' amounts are u64 *)
op leaf_ok (l : leaf) : bool =
  with l = LTransfer n => 0 <= n
  with l = LTip n => 0 <= n
  with l = LInvoke => true
  with l = LOther => true.

op is_inv (l : leaf) : bool =
  with l = LTransfer n => false
  with l = LTip n => false
  with l = LInvoke => true
  with l = LOther => false.

op has_inv (ls : leaf list) : bool = has is_inv ls.

(* lamports a leaf really pays out of the account *)
op ldrop (l : leaf) : int =
  with l = LTransfer n => n
  with l = LTip n => n
  with l = LInvoke => 0
  with l = LOther => 0.

(* what `walk` counts for a leaf, with the bound's worst case b in force *)
op lout (b : int option) (l : leaf) : int =
  with l = LTransfer n => n
  with l = LTip n => n
  with l = LInvoke => odflt 0 b
  with l = LOther => 0.

(* bound_out: the first lamport expectation on the account, |min (mn, 0)| *)
op bound_out (es : exp list) : int option =
  with es = [] => None
  with es = e :: rest => if e.`onvault then Some (- min e.`mn 0) else bound_out rest.

(* the Bound's worst case: with a clearance, bound_out (or 0) plus the wrapped SOL allowance w *)
op bnd (es : exp list) (cleared : bool) (w : int) : int option =
  if cleared then Some (odflt 0 (bound_out es) + w) else bound_out es.

op outflow (t : top) (cleared : bool) (w : int) : int =
  with t = Bare ls => sumz (map (lout None) ls)
  with t = Bnd es ls =>
    let b = bnd es cleared w in
    let inner = sumz (map (lout b) ls) in
    if b <> None /\ has_inv ls then max inner (odflt 0 b) else inner.

op paid (t : top) : int =
  with t = Bare ls => sumz (map ldrop ls)
  with t = Bnd es ls => sumz (map ldrop ls).

(* ---------------------------------------------------------------- parity *)

lemma bound_out_nonneg (es : exp list) (v : int) : bound_out es = Some v => 0 <= v.
proof.
elim: es => [|e es ih] //=; case: (e.`onvault) => he /=; [by move => <-; smt() | exact ih].
qed.

(* every expectation on the account's lamports was checked after the run: the real change d is at least its min *)
op checked (es : exp list) (d : int) : bool = all (fun e => e.`onvault => e.`mn <= d) es.

lemma parity (es : exp list) (d v : int) :
  checked es d => bound_out es = Some v => - d <= v.
proof.
elim: es => [|e es ih] //=; rewrite /checked /=; case: (e.`onvault) => he /=.
- by move => [h _] <-; smt().
- by move => h hv; apply: ih.
qed.

(* ---------------------------------------------------------------- soundness *)

lemma leaf_le (b : int option) (l : leaf) : (forall v, b = Some v => 0 <= v) => leaf_ok l => ldrop l <= lout b l.
proof. by move => hb; case: l => //=; case: b hb => //= v /(_ v). qed.

lemma drop_le_out (b : int option) (ls : leaf list) :
  (forall v, b = Some v => 0 <= v) => all leaf_ok ls => sumz (map ldrop ls) <= sumz (map (lout b) ls).
proof.
move => hb; elim: ls => [|l ls ih] //=; rewrite /sumz /= => -[hl hls].
have := leaf_le b l hb hl; have := ih hls; rewrite /sumz; smt().
qed.

(* one Invoke under the bound already counts the whole worst case *)
lemma inv_counts (v : int) (ls : leaf list) :
  0 <= v => all leaf_ok ls => has_inv ls => sumz (map ldrop ls) + v <= sumz (map (lout (Some v)) ls).
proof.
move => hv; elim: ls => [|l ls ih]; first by rewrite /has_inv.
move => /= [hl hls] hh.
case: (is_inv l) => hi.
- have hle := drop_le_out (Some v) ls _ hls; first smt().
  have hl' : l = LInvoke by move: hi; case: l hl hh.
  move: hle; rewrite hl' /sumz /=; smt().
- have hh' : has_inv ls by move: hh; rewrite /has_inv /= hi.
  have := ih hls hh'; have := leaf_le (Some v) l _ hl; first smt().
  rewrite /sumz /=; smt().
qed.

(* A Bound executed now: its lamports paid plus the wrapped SOL it spent (dw) is at most what the window is charged.
   dw is zero without a call, at most w with one (`after`), and only a cleared call spends any. *)
lemma sound_bound (es : exp list) (ls : leaf list) (cleared : bool) (w dw : int) :
  all leaf_ok ls => 0 <= w => 0 <= dw =>
  (cleared => dw <= w) => (!cleared => dw = 0) => (!has_inv ls => dw = 0) =>
  paid (Bnd es ls) + dw <= outflow (Bnd es ls) cleared w.
proof.
move => hok hw hdw hc hnc hni; rewrite /paid /outflow /=.
have hbo : forall v, bound_out es = Some v => 0 <= v by move => v; exact bound_out_nonneg.
have hb : forall v, bnd es cleared w = Some v => 0 <= v.
- move => v; rewrite /bnd; case: cleared hc hnc => _ _ /=; [move => <-; smt(bound_out_nonneg) | exact hbo].
have hd := drop_le_out (bnd es cleared w) ls hb hok.
case: (has_inv ls) => hi; last first.
- have -> : dw = 0 by exact hni. smt().
case: cleared hc hnc hb hd => hc hnc hb hd.
- have hv : 0 <= odflt 0 (bound_out es) + w by case: (bound_out es) hbo => //= v /(_ v) /#.
  have := inv_counts (odflt 0 (bound_out es) + w) ls hv hok hi.
  rewrite /bnd /= => hi2; have hle : dw <= odflt 0 (bound_out es) + w by smt(bound_out_nonneg).
  smt().
- have -> : dw = 0 by exact hnc. smt().
qed.

(* A Bare action executed now under a policy has no call (`walk` marks a bare Invoke never): it pays at most outflow. *)
lemma sound_bare (ls : leaf list) (cleared : bool) (w : int) :
  all leaf_ok ls => paid (Bare ls) <= outflow (Bare ls) cleared w.
proof. by move => hok; rewrite /paid /outflow /=; apply: drop_le_out. qed.

(* The two together, for every action the decoder accepts. *)
lemma sound (t : top) (cleared : bool) (w dw : int) :
  (forall es ls, t = Bnd es ls => all leaf_ok ls) => (forall ls, t = Bare ls => all leaf_ok ls) =>
  0 <= w => 0 <= dw => (cleared => dw <= w) => (!cleared => dw = 0) =>
  (forall es ls, t = Bnd es ls => !has_inv ls => dw = 0) => (forall ls, t = Bare ls => dw = 0) =>
  paid t + dw <= outflow t cleared w.
proof.
case: t => [ls | es ls] hb hbare hw hdw hc hnc hni hbz.
- have -> : dw = 0 by apply (hbz ls).
  have h := sound_bare ls cleared w _; first by apply (hbare ls).
  smt().
- apply (sound_bound es ls cleared w dw) => //; [by apply (hb es) | by apply (hni es ls)].
qed.
