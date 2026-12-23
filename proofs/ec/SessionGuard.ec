(* FR-CCR: session keys inside the hold and call model, machine-checked in EasyCrypt (A4 part 5).

   Setting. Session.ec proves a session moves at most the caps of its grants; HoldVeto.ec proves what the guard lets
   out of the account. This file runs the two together, as the programs do (programs/frccr and programs/frccr-fast,
   21 to 23 December 2026):

   - A grant (SessionGrant, SessionGrantFalcon, SessionGrantWots) is an owner action like any other. The guard counts
     its cap as outflow (guard.rs `walk`; test allow_list_and_sessions_count): under a policy it executes at once only
     if the cap fits the window, and is held otherwise. In HoldVeto terms it is a `Pay cap`: run now and charged, or
     held as `HPay cap` and charged when the held action executes. The session starts only then.
   - A vetoed grant never starts. A grant whose cap is refused by the session rules starts nothing (the guard still
     charges it, which only over-counts).
   - Session transfers are refused while the account is locked (session_transfer, session_transfer_falcon and
     session_transfer_wots each require !locked), and they never call another program: each pays lamports to the one
     account it names, so the call rule and the account snapshots of HoldVeto.ec have nothing to cover for them.
   - Revocations and rotations end the session (Session.ec); here the adversary may send them at any time.

   The Winternitz session (scheme 2) follows the same rules as the Falcon one in what matters here: a non-zero key, the
   expiry, the counter, spent + l <= cap, so Session.ec's XferFal stands for both.

   Theorem (session_inside_guard). From a fresh session state, over any schedule of guard events, grants and session
   events, the lamports session transfers move are at most the growth of HoldVeto's `out`, the total the guard charged.
   So HoldVeto.bounded_loss, which bounds that growth by the cap per window, bounds sessions too.
   Lemma (locked_sessions_pay_nothing). While locked, a session transfer moves nothing. *)

require import AllCore List.
require HoldVeto Session.

type grant = { sc : int; k : int; x : int; c : int }.
type js = { h : HoldVeto.st; s : Session.st; pend : grant option }.
type jev = [ JGrant of grant | JH of HoldVeto.ev | JS of Session.ev ].

op gev (g : grant) = Session.Grant g.`sc g.`k g.`x g.`c.

op is_grant (e : Session.ev) =
  with e = Session.Grant sc k x c => true with e = Session.Revoke => false with e = Session.Rotate => false
  with e = Session.XferEd t l => false with e = Session.XferFal t q l => false.
op is_xfer (e : Session.ev) =
  with e = Session.Grant sc k x c => false with e = Session.Revoke => false with e = Session.Rotate => false
  with e = Session.XferEd t l => true with e = Session.XferFal t q l => true.

(* a grant: run now (and the session starts) or held (and remembered); a busy hold refuses it *)
op jgrant (j : js) (g : grant) : js =
  if HoldVeto.acc j.`h (HoldVeto.Pay g.`c) /\ HoldVeto.inside j.`h g.`c
  then {| h = HoldVeto.step j.`h (HoldVeto.Pay g.`c); s = Session.step j.`s (gev g); pend = j.`pend |}
  else {| h = HoldVeto.step j.`h (HoldVeto.Pay g.`c); s = j.`s;
          pend = if j.`h.`held \/ !HoldVeto.acc j.`h (HoldVeto.Pay g.`c) then j.`pend else Some g |}.

(* a guard event: an executed hold that was a grant starts the session; a veto or an execution clears the memory *)
op jh (j : js) (e : HoldVeto.ev) : js =
  let ok = HoldVeto.acc j.`h e in
  {| h = HoldVeto.step j.`h e;
     s = if ok /\ HoldVeto.isexec e /\ j.`pend <> None then Session.step j.`s (gev (oget j.`pend)) else j.`s;
     pend = if ok /\ (HoldVeto.isveto e \/ HoldVeto.isexec e) then None else j.`pend |}.

(* a session event: grants only come through jgrant, and transfers are refused while locked *)
op js_ (j : js) (e : Session.ev) : js =
  if is_grant e \/ (is_xfer e /\ j.`h.`locked) then j
  else {| h = j.`h; s = Session.step j.`s e; pend = j.`pend |}.

op jstep (j : js) (e : jev) : js =
  with e = JGrant g => jgrant j g
  with e = JH he => jh j he
  with e = JS se => js_ j se.

op jrun (j : js) (es : jev list) = foldl jstep j es.

(* ---------------------------------------------------------------- the guard side: held amounts are never negative *)

op hk_nn (k : HoldVeto.hkind) =
  with k = HoldVeto.HPay a => 0 <= a
  with k = HoldVeto.HCap c => true
  with k = HoldVeto.HCall a ids f => 0 <= a.

op hk_ok (h : HoldVeto.st) = hk_nn h.`hk.

lemma hk_step (h : HoldVeto.st) (e : HoldVeto.ev) : hk_ok h => hk_ok (HoldVeto.step h e).
proof.
move => hk; rewrite /HoldVeto.step; case: (HoldVeto.acc h e) => ha //=.
case: e ha => [a|d|a ids bd f|c| |b|n] ha /=.
- rewrite /HoldVeto.inside /HoldVeto.run_now /HoldVeto.hold; case: (h.`locked) => /=;
    [case: (a = 0) | case: (HoldVeto.spn h + a <= h.`cap)] => /=; case: (h.`held) => /=; move: hk; rewrite /hk_ok /hk_nn /#.
- rewrite /HoldVeto.hold; case: (h.`held) => //=; move: hk; rewrite /hk_ok /hk_nn /#.
- have h0 : 0 <= a by move: ha; rewrite /HoldVeto.callin_ok => /> /#.
  rewrite /HoldVeto.eff_in; case: (!h.`locked /\ HoldVeto.spn h + a <= h.`cap) => /= _.
  + case: (HoldVeto.post h ids bd f) => //= _; move: hk; rewrite /hk_ok /hk_nn /HoldVeto.run_call /HoldVeto.with_ca /HoldVeto.run_now /#.
  + rewrite /HoldVeto.hold; case: (h.`held) => //=; move: hk; rewrite /hk_ok /hk_nn /#.
- rewrite /HoldVeto.run_now /HoldVeto.hold; case: (c <= h.`cap) => /=; case: (h.`held) => //=; move: hk; rewrite /hk_ok /hk_nn /#.
- have := HoldVeto.exec_k_fields h h.`hk; move: hk; rewrite /hk_ok /hk_nn /#.
- by move: hk; rewrite /hk_ok /hk_nn /#.
- by move: hk; rewrite /hk_ok /hk_nn /#.
qed.

(* executing a held action charges its amount, so out only grows, whatever the event *)
lemma out_grows (h : HoldVeto.st) (e : HoldVeto.ev) : hk_ok h => h.`out <= (HoldVeto.step h e).`out.
proof.
move => hk; case: (HoldVeto.acc h e /\ HoldVeto.isexec e) => hx; last by apply HoldVeto.out_mono_step.
case: e hx => [a|d|a ids bd f|c| |b|n] //= ha.
have -> : HoldVeto.step h HoldVeto.Exec = HoldVeto.exec_k h h.`hk by rewrite /HoldVeto.step /=; smt().
move: hk; rewrite /hk_ok /hk_nn; case: (h.`hk) => [a|c|a ids f] /=;
  rewrite /HoldVeto.unhold /HoldVeto.run_now /HoldVeto.with_ca /= /#.
qed.

(* ---------------------------------------------------------------- the session side *)

lemma granted_step (s : Session.st) (e : Session.ev) :
  !is_grant e => (Session.step s e).`granted = s.`granted.
proof.
rewrite /Session.step; case: (Session.acc s e) => // _.
by case: e => [sc k x c||| t l | t q l] //=; rewrite /Session.eff /Session.ended.
qed.

lemma granted_grant (s : Session.st) (g : grant) :
  0 <= g.`c => (Session.step s (gev g)).`granted <= s.`granted + g.`c.
proof. by move => hc; rewrite /Session.step /gev /=; case: (Session.acc s (Session.Grant g.`sc g.`k g.`x g.`c)) => _ /=; smt(). qed.

(* ---------------------------------------------------------------- the joint invariant *)

op inv (o0 : int) (j : js) =
  Session.inv j.`s /\ hk_ok j.`h /\ j.`s.`granted <= j.`h.`out - o0
  /\ (forall g, j.`pend = Some g => j.`h.`held /\ j.`h.`hk = HoldVeto.HPay g.`c /\ 0 <= g.`c).

lemma inv_jgrant (o0 : int) (j : js) (g : grant) : inv o0 j => inv o0 (jgrant j g).
proof.
move => [hs [hk [hg hp]]]; rewrite /jgrant.
case: (HoldVeto.acc j.`h (HoldVeto.Pay g.`c) /\ HoldVeto.inside j.`h g.`c) => hin /=.
- have hc : 0 <= g.`c by smt().
  have hout : (HoldVeto.step j.`h (HoldVeto.Pay g.`c)).`out = j.`h.`out + g.`c.
  + by move: hin => [ha hi]; rewrite /HoldVeto.step /= ha /= hi /= /HoldVeto.run_now.
  have hkeep : (HoldVeto.step j.`h (HoldVeto.Pay g.`c)).`held = j.`h.`held
             /\ (HoldVeto.step j.`h (HoldVeto.Pay g.`c)).`hk = j.`h.`hk.
  + by move: hin => [ha hi]; rewrite /HoldVeto.step /= ha /= hi /= /HoldVeto.run_now.
  rewrite /inv /=; split; first by apply Session.inv_step.
  split; first by apply hk_step.
  split; first by have := granted_grant j.`s g hc; smt().
  by move => g' hg'; have := hp g' hg'; smt().
- have hmono := out_grows j.`h (HoldVeto.Pay g.`c) hk.
  rewrite /inv /=; split => //; split; first by apply hk_step.
  split; first by smt().
  move => g'; case: (j.`h.`held \/ !HoldVeto.acc j.`h (HoldVeto.Pay g.`c)) => hb /= hg'.
  + (* a busy or refused grant leaves the hold as it was *)
    have hst : HoldVeto.step j.`h (HoldVeto.Pay g.`c) = j.`h.
    * rewrite /HoldVeto.step /=; case: (0 <= g.`c) => hc0 //=.
      have hi : !HoldVeto.inside j.`h g.`c by smt().
      have hh0 : j.`h.`held by smt().
      by rewrite hi /= /HoldVeto.hold hh0.
    by rewrite hst; apply hp; move: hg'; rewrite hb.
  + (* a new hold of this grant *)
    have hgg : g = g' by move: hg'; rewrite hb.
    rewrite -hgg.
    have hnh : !j.`h.`held by smt().
    have hc0 : 0 <= g.`c by smt().
    have hi : !HoldVeto.inside j.`h g.`c by smt().
    by rewrite /HoldVeto.step /= hc0 /= hi /= /HoldVeto.hold hnh.
qed.

lemma isexec_exec (e : HoldVeto.ev) : HoldVeto.isexec e => e = HoldVeto.Exec.
proof. by case: e. qed.

(* a guard event other than an accepted veto or execution leaves a held action held, and as it was *)
lemma held_kept (h : HoldVeto.st) (e : HoldVeto.ev) :
  h.`held => !(HoldVeto.acc h e /\ (HoldVeto.isveto e \/ HoldVeto.isexec e)) =>
  (HoldVeto.step h e).`held /\ (HoldVeto.step h e).`hk = h.`hk.
proof.
move=> hh; rewrite /HoldVeto.step; case: (HoldVeto.acc h e) => ha /=; last by [].
case: e ha => [a|d|a ids bd f|c| |b|n] ha hx /=.
- by rewrite /HoldVeto.hold hh /=; case: (HoldVeto.inside h a) => /=; rewrite /HoldVeto.run_now.
- by rewrite /HoldVeto.hold hh.
- by case: (HoldVeto.eff_in_cases h a ids bd f) => [|[|]] /> *; smt(HoldVeto.run_call_fields).
- by rewrite /HoldVeto.hold hh /=; case: (c <= h.`cap) => /=; rewrite /HoldVeto.run_now.
- by move: hx => /=.
- by move: hx => /=.
- by smt().
qed.

lemma inv_jh (o0 : int) (j : js) (e : HoldVeto.ev) : inv o0 j => inv o0 (jh j e).
proof.
move => [hs [hk [hg hp]]]; rewrite /jh /=.
have hmono := out_grows j.`h e hk.
case: (HoldVeto.acc j.`h e /\ HoldVeto.isexec e /\ j.`pend <> None) => hx /=.
- (* the held grant executes: the guard charges its cap, the session starts *)
  have he : e = HoldVeto.Exec by apply isexec_exec; smt().
  have hpn : j.`pend <> None by smt().
  have [g hpg] : exists g, j.`pend = Some g by exists (oget j.`pend); smt().
  have [hh [hhk hc]] := hp g hpg.
  have hst : HoldVeto.step j.`h HoldVeto.Exec = HoldVeto.exec_k j.`h j.`h.`hk by rewrite /HoldVeto.step /=; smt().
  have hout : (HoldVeto.step j.`h e).`out = j.`h.`out + g.`c.
  + by rewrite he hst hhk /= /HoldVeto.unhold /HoldVeto.run_now.
  have -> : (HoldVeto.acc j.`h e /\ (HoldVeto.isveto e \/ HoldVeto.isexec e)) = true by smt().
  rewrite /inv /= hpg /=.
  split; first by apply Session.inv_step.
  split; first by apply hk_step.
  by have := granted_grant j.`s g hc; smt().
- rewrite /inv /=; split => //; split; first by apply hk_step.
  split; first by smt().
  move => g; case: (HoldVeto.acc j.`h e /\ (HoldVeto.isveto e \/ HoldVeto.isexec e)) => hv /=; first by [].
  move => hpg; have [hh [hhk hc]] := hp g hpg.
  have [h1 h2] := held_kept j.`h e hh hv.
  by rewrite h1 h2 hhk.
qed.

lemma inv_js (o0 : int) (j : js) (e : Session.ev) : inv o0 j => inv o0 (js_ j e).
proof.
move => [hs [hk [hg hp]]]; rewrite /js_; case: (is_grant e \/ (is_xfer e /\ j.`h.`locked)) => hb /=; first by smt().
have hng : !is_grant e by smt().
rewrite /inv /=; split; first by apply Session.inv_step.
by split => //; split => //; rewrite granted_step.
qed.

lemma inv_jstep (o0 : int) (j : js) (e : jev) : inv o0 j => inv o0 (jstep j e).
proof. by case: e => [g|he|se] /=; [apply inv_jgrant | apply inv_jh | apply inv_js]. qed.

lemma inv_jrun (o0 : int) (es : jev list) (j : js) : inv o0 j => inv o0 (jrun j es).
proof.
elim: es j => [|e es ih] j hj; first by rewrite /jrun.
by rewrite /jrun /= -/(jrun (jstep j e) es); apply ih; apply inv_jstep.
qed.

(* ---------------------------------------------------------------- the theorems *)

lemma session_inside_guard (h0 : HoldVeto.st) (es : jev list) :
  hk_ok h0 =>
  let j = jrun {| h = h0; s = Session.init; pend = None |} es in
  j.`s.`out <= j.`h.`out - h0.`out.
proof.
move => hk /=; have := inv_jrun h0.`out es {| h = h0; s = Session.init; pend = None |} _.
- rewrite /inv /=; split; first exact Session.inv_init.
  by split; [exact hk | rewrite /Session.init].
move => [hs [_ [hg _]]]; move: hs; rewrite /Session.inv; smt().
qed.

lemma locked_sessions_pay_nothing (j : js) (e : Session.ev) :
  j.`h.`locked => is_xfer e => js_ j e = j.
proof. by move => hl hx; rewrite /js_ hx hl. qed.
