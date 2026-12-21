(* FR-CCR: the recovery claim (A9), machine-checked in EasyCrypt. Extends the mode machine of Recovery.ec.

   Setting. Recovery.ec's vault (mode, the two tracks' counters, the epoch) plus the clock and the claim, transcribed
   from programs/frccr/src/lib.rs (14 December 2026: recovery_claim, recovery_finish, reveal's cancel on the main
   track, Rotate, Vault::advance):
     now             the slot. Tick n moves it forward by n > 0.
     claim           0, or the slot a pending claim started (at least 1).
     Claim           the recovery key opens a claim: needs MAIN, no claim pending, and a recovery attempt to spare
                     after this one (rj + 1 < A). It retires one recovery attempt (rj + 1) and sets claim.
     Finish          anyone ends a claim whose wait is over (claim + D <= now): the account moves to RECOVERY, where
                     the recovery track's only action is a rotation (Recovery.ec, recovery_only_rotates).
     Exec t k, Die   as in Recovery.ec. An executed reveal on the main track cancels a pending claim; a rotation
                     clears it; a main track that runs out (MAIN to RECOVERY) clears it.
     gen             a ghost counter of claims ever opened: it tells one claim from a later one at the same slot.
   The adversary schedules every event, the recovery key's claims included.

   Lemma (owner_cancels). An executed main-track action leaves no claim pending.
   Lemma (silence_or_cancel). Across any schedule in which no new claim is opened, one executed main-track action
     means no claim is pending at the end.
   Lemma (finish_needs_silence). If a recovery finishes on the claim pending in s (no other claim opened between),
     then nothing executed on the main track in between, and at least D slots passed since that claim. So whoever
     holds the everyday key, acting at any time in the D slots, stops a recovery they did not ask for.
   Lemma (claims_cost_attempts). Each claim burns one recovery attempt, and a claim is refused when it would burn
     the last: claims alone cannot freeze an account.
   Lemma (frozen_stays). A frozen account executes nothing and stays frozen.
   Lemma (recovery_reasons). In RECOVERY, either the main track ran out (A deaths this epoch) or a claim finished. *)

require import AllCore List.

op MAIN = 0.
op RECOVERY = 1.
op FROZEN = 2.
op TMAIN = 0.
op TREC = 1.

op A : int.
axiom A_pos : 1 < A.
op D : int.
axiom D_pos : 0 < D.

type kind = [ Rot | Other ].
type ev = [ Exec of int & kind | Die | Claim | Finish | Tick of int ].
type st = { mode : int; epoch : int; mj : int; rj : int; now : int; claim : int; gen : int; fin : bool }.

op cur (s : st) = if s.`mode = RECOVERY then TREC else TMAIN.

op acc (s : st) (e : ev) : bool =
  with e = Exec t k => s.`mode <> FROZEN /\ t = cur s /\ (t = TREC => k = Rot)
  with e = Die      => s.`mode <> FROZEN
  with e = Claim    => s.`mode = MAIN /\ s.`claim = 0 /\ s.`rj + 1 < A
  with e = Finish   => s.`mode = MAIN /\ s.`claim <> 0 /\ s.`claim + D <= s.`now
  with e = Tick n   => 0 < n.

op eff (s : st) (e : ev) : st =
  with e = Exec t k =>
    if k = Rot then {| mode = MAIN; epoch = s.`epoch + 1; mj = 0; rj = 0; now = s.`now; claim = 0; gen = s.`gen; fin = false |}
    else {| mode = s.`mode; epoch = s.`epoch; mj = s.`mj; rj = s.`rj; now = s.`now;
            claim = if t = TMAIN then 0 else s.`claim; gen = s.`gen; fin = s.`fin |}
  with e = Die =>
    if cur s = TMAIN
    then {| mode = if A <= s.`mj + 1 then RECOVERY else s.`mode; epoch = s.`epoch; mj = s.`mj + 1; rj = s.`rj;
            now = s.`now; claim = if A <= s.`mj + 1 then 0 else s.`claim; gen = s.`gen; fin = s.`fin |}
    else {| mode = if A <= s.`rj + 1 then FROZEN else s.`mode; epoch = s.`epoch; mj = s.`mj; rj = s.`rj + 1;
            now = s.`now; claim = s.`claim; gen = s.`gen; fin = s.`fin |}
  with e = Claim =>
    {| mode = s.`mode; epoch = s.`epoch; mj = s.`mj; rj = s.`rj + 1; now = s.`now;
       claim = if 1 <= s.`now then s.`now else 1; gen = s.`gen + 1; fin = s.`fin |}
  with e = Finish =>
    {| mode = RECOVERY; epoch = s.`epoch; mj = s.`mj; rj = s.`rj; now = s.`now; claim = 0; gen = s.`gen; fin = true |}
  with e = Tick n =>
    {| mode = s.`mode; epoch = s.`epoch; mj = s.`mj; rj = s.`rj; now = s.`now + n; claim = s.`claim; gen = s.`gen; fin = s.`fin |}.

op step (s : st) (e : ev) = if acc s e then eff s e else s.
op run (s : st) (es : ev list) = foldl step s es.
op init = {| mode = MAIN; epoch = 0; mj = 0; rj = 0; now = 0; claim = 0; gen = 0; fin = false |}.

(* executed main-track actions along a schedule *)
op mex (s : st) (e : ev) : int =
  with e = Exec t k => if acc s (Exec t k) /\ t = TMAIN then 1 else 0
  with e = Die      => 0
  with e = Claim    => 0
  with e = Finish   => 0
  with e = Tick n   => 0.

op mexecs (s : st) (es : ev list) : int =
  with es = [] => 0
  with es = e :: rest => mex s e + mexecs (step s e) rest.

lemma run_cons (s : st) (e : ev) (es : ev list) : run s (e :: es) = run (step s e) es.
proof. by rewrite /run. qed.

lemma recovery_only_rotates (s : st) (k : kind) : acc s (Exec TREC k) => k = Rot.
proof. by rewrite /acc => /> _ _ ->. qed.

lemma owner_cancels (s : st) (k : kind) : acc s (Exec TMAIN k) => (step s (Exec TMAIN k)).`claim = 0.
proof. by move=> h; rewrite /step h /=; case: k h. qed.

lemma finish_waits (s : st) : acc s Finish => s.`claim <> 0 /\ s.`claim + D <= s.`now.
proof. by rewrite /acc => /> /#. qed.

(* the clock and the claim counter only go forward *)
lemma step_mono (s : st) (e : ev) : s.`now <= (step s e).`now /\ s.`gen <= (step s e).`gen.
proof.
rewrite /step; case: (acc s e) => // ha; move: ha.
by case: e => [t k||||n] /=; [case: k => /= | | | |]; smt().
qed.

lemma run_mono (es : ev list) (s : st) : s.`now <= (run s es).`now /\ s.`gen <= (run s es).`gen.
proof.
elim: es s => [|e es ih] s; first by rewrite /run.
rewrite run_cons; have := step_mono s e; have := ih (step s e); smt().
qed.

(* a step that opens no claim never sets one: a nonzero claim after it is the same claim as before *)
lemma step_keeps (s : st) (e : ev) :
  (step s e).`gen = s.`gen => (step s e).`claim = 0 \/ (step s e).`claim = s.`claim.
proof.
rewrite /step; case: (acc s e) => // ha.
by case: e ha => [t k||||n] /=; [case: k => /= | | | |]; smt().
qed.

lemma run_keeps (es : ev list) (s : st) :
  (run s es).`gen = s.`gen => (run s es).`claim = 0 \/ (run s es).`claim = s.`claim.
proof.
elim: es s => [|e es ih] s; first by rewrite /run.
rewrite run_cons => hg.
have [h1 h2] := step_mono s e; have [h3 h4] := run_mono es (step s e).
have hs : (step s e).`gen = s.`gen by smt().
have := step_keeps s e hs; have := ih (step s e) _; smt().
qed.

(* once no claim is pending, none appears without a new one being opened *)
lemma run_stays_clear (es : ev list) (s : st) :
  s.`claim = 0 => (run s es).`gen = s.`gen => (run s es).`claim = 0.
proof. by move=> h0 hg; have := run_keeps es s hg; smt(). qed.

lemma mex_range (s : st) (e : ev) : 0 <= mex s e <= 1.
proof. by case: e => [t k||||n] //=; smt(). qed.

lemma mexecs_ge0 (es : ev list) (s : st) : 0 <= mexecs s es.
proof. by elim: es s => [|e es ih] s //=; smt(mex_range). qed.

lemma silence_or_cancel (es : ev list) (s : st) :
  (run s es).`gen = s.`gen => 0 < mexecs s es => (run s es).`claim = 0.
proof.
elim: es s => [|e es ih] s; first by rewrite /mexecs.
rewrite run_cons /= => hg.
have [_ h2] := step_mono s e; have [_ h4] := run_mono es (step s e).
have hs : (step s e).`gen = s.`gen by smt().
have hrg : (run (step s e) es).`gen = (step s e).`gen by smt().
case: (0 < mexecs (step s e) es) => [hr _ | hr hm]; first exact: ih.
have hm1 : mex s e = 1 by smt(mex_range mexecs_ge0).
apply: run_stays_clear hrg.
clear hm hr hg h2 h4 ih hs.
move: hm1; case: e => [t k||||n] //=.
by rewrite /step /acc /eff /=; case: k => /=; smt().
qed.

lemma finish_needs_silence (es : ev list) (s : st) :
  s.`claim <> 0 => (run s es).`gen = s.`gen => acc (run s es) Finish =>
  mexecs s es = 0 /\ s.`claim + D <= (run s es).`now.
proof.
move=> hc hg hf; have [hfc hfd] := finish_waits _ hf.
have hk : (run s es).`claim = s.`claim by have := run_keeps es s hg; smt().
split; last by smt().
case: (0 < mexecs s es) => [hm | hm]; first by have := silence_or_cancel es s hg hm; smt().
smt(mexecs_ge0).
qed.

lemma claims_cost_attempts (s : st) :
  acc s Claim => (step s Claim).`rj = s.`rj + 1 /\ (step s Claim).`rj < A /\ (step s Claim).`mode = s.`mode.
proof. by move=> h; rewrite /step h /eff /=; move: h; rewrite /acc; smt(). qed.

lemma frozen_stays (es : ev list) (s : st) :
  s.`mode = FROZEN => (run s es).`mode = FROZEN.
proof.
elim: es s => [|e es ih] s h; first by rewrite /run.
rewrite run_cons; apply ih.
rewrite /step; case: (acc s e) => // ha; move: ha.
by case: e => [t k||||n] /=; rewrite /acc /eff h /MAIN /FROZEN.
qed.

lemma frozen_executes_nothing (s : st) (t : int) (k : kind) : s.`mode = FROZEN => !acc s (Exec t k).
proof. by move=> h /=; rewrite h. qed.

(* the mode invariant, with the claim: why the account is where it is *)
op inv (s : st) =
  0 <= s.`mj /\ 0 <= s.`rj /\ (s.`mode = MAIN \/ s.`mode = RECOVERY \/ s.`mode = FROZEN)
  /\ (s.`claim <> 0 => s.`mode = MAIN)
  /\ (s.`mode = RECOVERY => A <= s.`mj \/ s.`fin)
  /\ (s.`mode = FROZEN => A <= s.`rj).

lemma inv_init : inv init.
proof. by rewrite /inv /init /MAIN /RECOVERY /FROZEN. qed.

lemma inv_step (s : st) (e : ev) : inv s => inv (step s e).
proof.
rewrite /step; case: (acc s e) => // ha; move: ha.
case: e => [t k||||n] /=.
- by case: k => /=; rewrite /acc /eff /inv /cur /MAIN /RECOVERY /FROZEN /TMAIN /TREC; smt().
- by rewrite /acc /eff /inv /cur /MAIN /RECOVERY /FROZEN /TMAIN /TREC; smt(A_pos).
- by rewrite /acc /eff /inv /MAIN /RECOVERY /FROZEN; smt().
- by rewrite /acc /eff /inv /MAIN /RECOVERY /FROZEN; smt().
- by rewrite /acc /eff /inv; smt().
qed.

lemma inv_run (es : ev list) (s : st) : inv s => inv (run s es).
proof.
elim: es s => [|e es ih] s hs; first by rewrite /run.
by rewrite run_cons; apply ih; apply inv_step.
qed.

lemma recovery_reasons (es : ev list) :
  (run init es).`mode = RECOVERY => A <= (run init es).`mj \/ (run init es).`fin.
proof. by have := inv_run es init inv_init; rewrite /inv. qed.

lemma current_track_only (s : st) (t : int) (k : kind) :
  inv s => acc s (Exec t k) => (t = TMAIN => s.`mode = MAIN) /\ (t = TREC => s.`mode = RECOVERY).
proof. by rewrite /inv /acc /cur /TMAIN /TREC /MAIN /RECOVERY /FROZEN; smt(). qed.
