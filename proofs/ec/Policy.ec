(* FR-CCR: policy changes (docs/GUARD.md section 4), machine-checked in EasyCrypt.

   Setting. guard::tightens and the SetPolicy arm of guard::classify_with, transcribed 23 December 2026. A policy is
   a cap and an allow list of addresses. The list does two jobs, and they pull in opposite directions:
     callable x   a program a call may reach without being held: only a listed one (no list, every call is held);
     payable x    an address a transfer may pay inside the cap: any while there is no list, else only a listed one.
   Adding the first entry narrows payable but widens callable, so a change that adds any entry must wait out the
   hold. The adversary holds the everyday key, so it requests any change it likes, and it schedules every veto and
   every tick of the clock. The rest of the guard (the window, the call rule) is HoldVeto.ec; here the cap is only
   the number a change may lower at once.
     now          the slot. Tick n moves it forward by n > 0.
     cap, allow   the policy.
     held         a change is waiting; hc, ha are what it sets and hset the slot it was held at.
     locked       set by a recovery or duress veto.

   Theorems. tighten_now: a change that tightens runs at once. reach_grows_only_by_exec: whenever callable or payable
   gains an address, the step was the execution of a held change that had waited T slots, and the list it set is the
   held one. cap_rises_only_by_exec: the same for the cap. Negative check: under the rule before 23 December, which
   counted any change to an empty list as tightening, callable grows with no hold (old_rule_widens_at_once). *)

require import AllCore List.

op T : int.
axiom T_pos : 0 < T.

type st = { now : int; cap : int; allow : int list; held : bool; hc : int; ha : int list; hset : int; locked : bool }.
type ev = [ SetPolicy of int & int list | Exec | Veto of bool | Tick of int ].

op callable (s : st) (x : int) = x \in s.`allow.
op payable (s : st) (x : int) = s.`allow = [] \/ x \in s.`allow.

(* guard::tightens: the cap does not rise, no entry is new, and a list is not dropped (no list pays anyone) *)
op tightens (s : st) (c : int) (a : int list) =
  c <= s.`cap /\ all (fun x => x \in s.`allow) a /\ (s.`allow = [] \/ a <> []).

op set_now (s : st) (c : int) (a : int list) : st =
  {| now = s.`now; cap = c; allow = a; held = s.`held; hc = s.`hc; ha = s.`ha; hset = s.`hset; locked = s.`locked |}.

(* one hold at a time: a second loosening while one waits is refused *)
op hold (s : st) (c : int) (a : int list) : st =
  if s.`held then s else
  {| now = s.`now; cap = s.`cap; allow = s.`allow; held = true; hc = c; ha = a; hset = s.`now; locked = s.`locked |}.

op eff (s : st) (e : ev) : st =
  with e = SetPolicy c a => if !s.`locked /\ tightens s c a then set_now s c a else hold s c a
  with e = Exec =>
    if s.`held /\ !s.`locked /\ s.`hset + T <= s.`now then
      {| now = s.`now; cap = s.`hc; allow = s.`ha; held = false; hc = s.`hc; ha = s.`ha; hset = s.`hset; locked = s.`locked |}
    else s
  with e = Veto r =>
    {| now = s.`now; cap = s.`cap; allow = s.`allow; held = false; hc = s.`hc; ha = s.`ha; hset = s.`hset; locked = s.`locked \/ r |}
  with e = Tick n =>
    if 0 < n then
      {| now = s.`now + n; cap = s.`cap; allow = s.`allow; held = s.`held; hc = s.`hc; ha = s.`ha; hset = s.`hset; locked = s.`locked |}
    else s.

op step (s : st) (e : ev) = eff s e.

lemma tighten_now (s : st) (c : int) (a : int list) :
  !s.`locked => tightens s c a => (step s (SetPolicy c a)).`cap = c /\ (step s (SetPolicy c a)).`allow = a.
proof. by move=> hl ht; rewrite /step /= hl ht /set_now. qed.

(* a change that runs at once never adds a callable or payable address *)
lemma tightening_keeps_reach (s : st) (c : int) (a : int list) (x : int) :
  tightens s c a => (callable (set_now s c a) x => callable s x) /\ (payable (set_now s c a) x => payable s x).
proof.
rewrite /tightens /callable /payable /set_now /= => -[_ [hall hne]].
have hin : forall y, y \in a => y \in s.`allow by move=> y hy; have := allP (fun x => x \in s.`allow) a; rewrite hall /= => /(_ y hy).
split; first by apply hin.
case=> [ha|hx]; last by right; apply hin.
by left; move: hne; rewrite ha.
qed.

(* Theorem. Reach grows only by executing a held change after its hold, and then to exactly the held list. *)
lemma reach_grows_only_by_exec (s : st) (e : ev) (x : int) :
  (!callable s x /\ callable (step s e) x) \/ (!payable s x /\ payable (step s e) x) =>
  e = Exec /\ s.`held /\ !s.`locked /\ s.`hset + T <= s.`now /\ (step s e).`allow = s.`ha.
proof.
rewrite /step; case: e => [c a| |r|n] /=.
- case: (!s.`locked /\ tightens s c a) => [[_ ht]|_].
  + by have := tightening_keeps_reach s c a x ht; smt().
  + by rewrite /hold; case: (s.`held) => /= _; smt().
- by case: (s.`held /\ !s.`locked /\ s.`hset + T <= s.`now) => /=; smt().
- by rewrite /callable /payable /=; smt().
- by case: (0 < n) => /=; rewrite /callable /payable /=; smt().
qed.

lemma cap_rises_only_by_exec (s : st) (e : ev) :
  s.`cap < (step s e).`cap => e = Exec /\ s.`held /\ !s.`locked /\ s.`hset + T <= s.`now.
proof.
rewrite /step; case: e => [c a| |r|n] /=.
- rewrite /tightens /set_now /hold; case: (!s.`locked /\ (c <= s.`cap /\ all (fun x => x \in s.`allow) a /\ (s.`allow = [] \/ a <> []))) => /=.
  + smt().
  + by case: (s.`held) => /=; smt().
- by case: (s.`held /\ !s.`locked /\ s.`hset + T <= s.`now) => /=; smt().
- by smt().
- by case: (0 < n) => /=; smt().
qed.

(* Over any sequence: an address callable at the end and not at the start was put there by a held change that
   waited T slots. *)
op run (s : st) (es : ev list) = foldl step s es.

lemma run_cons (s : st) (e : ev) (es : ev list) : run s (e :: es) = run (step s e) es.
proof. by rewrite /run. qed.

lemma run_reach (es : ev list) (s : st) (x : int) :
  !callable s x => callable (run s es) x =>
  exists es1 es2, es = es1 ++ Exec :: es2 /\ (run s es1).`held /\ !(run s es1).`locked
                  /\ (run s es1).`hset + T <= (run s es1).`now /\ x \in (run s es1).`ha.
proof.
elim: es s => [|e es ih] s; first by rewrite /run /= => ->.
rewrite run_cons => h0 hend; case: (callable (step s e) x) => h1.
- have hr : e = Exec /\ s.`held /\ !s.`locked /\ s.`hset + T <= s.`now /\ (step s e).`allow = s.`ha.
  + by apply (reach_grows_only_by_exec s e x); left.
  case: hr => he [hh [hl [ht hal]]].
  exists [] es; rewrite /run /= he /=; do! split => //.
  by move: h1; rewrite /callable hal.
- case: (ih (step s e) h1 hend) => es1 es2 [-> [hh [hl [ht hx]]]].
  by exists (e :: es1) es2; rewrite run_cons.
qed.

(* Negative check: the rule before 23 December. Any change to an empty list counted as tightening, so a stolen
   everyday key could list a program (an escrow that pays whoever calls it) and call it at once. *)
op tightens_old (s : st) (c : int) (a : int list) =
  c <= s.`cap /\ (if s.`allow = [] then true else a <> [] /\ all (fun x => x \in s.`allow) a).

op step_old (s : st) (e : ev) =
  with e = SetPolicy c a => if !s.`locked /\ tightens_old s c a then set_now s c a else hold s c a
  with e = Exec => eff s Exec
  with e = Veto r => eff s (Veto r)
  with e = Tick n => eff s (Tick n).

lemma old_rule_widens_at_once (s : st) (x : int) :
  !s.`locked => s.`allow = [] =>
  !callable s x /\ callable (step_old s (SetPolicy s.`cap [x])) x.
proof. by move=> hl he; rewrite /callable /= /tightens_old hl he /set_now. qed.
