(* FR-CCR: the recovery track and the mode machine (A4 part 2), machine-checked in EasyCrypt.

   Setting. The vault's mode and its two tracks' attempt counters, transcribed from programs/frccr/src/lib.rs
   (13 December 2026: reveal's require_current and RecoveryOnlyRotates, the Rotate effect, Vault::advance):
     mode            MAIN (0), RECOVERY (1) or FROZEN (2); the current track is main in MAIN and recovery in RECOVERY.
     Exec t k        an executed reveal on track t of an action of kind k (Rot for Rotate, Other for anything else):
                     needs mode <> FROZEN and t the current track, and on the recovery track k = Rot. A Rotate, from
                     either track, installs new roots, resets both tracks' counters, starts a new epoch and returns to
                     MAIN.
     Die             the current attempt dies (its reveal phase ended without a valid reveal): that track's counter
                     goes up by one; when it reaches A, MAIN moves to RECOVERY and RECOVERY moves to FROZEN.
   The adversary schedules any sequence of these, which includes every way of burning attempts; whether an Exec is the
   owner's is the per-track protocol bound's business, below.

   Lemma (recovery_only_rotates). Nothing but a rotation ever executes on the recovery track.
   Lemma (current_track_only). An execution on the main track happens only in MAIN, on the recovery track only in
     RECOVERY: once the main key's track is exhausted, the main key can do nothing until a rotation.
   Lemma (frozen_is_final). A frozen account executes nothing and stays frozen.
   Lemma (modes_cost_attempts). In RECOVERY the main track has had at least A deaths this epoch; when FROZEN, both
     tracks have. Every death is a burned attempt, which costs whoever burns it at least M * d(j) (E1,
     docs/FREEZE-ECONOMICS.md), so moving an account to recovery costs at least M * S(A) and freezing it twice that.

   Composition with the protocol bound (stated, the step is a union bound). Each track is an instance of Protocol.ec
   with its own key and trees, and Key_Mult.thy already counts every key of every account, recovery keys included, in
   its U. So an execution that is not its track key holder's request has probability at most the main track's bound
   plus the recovery track's, and by recovery_only_rotates the recovery term can only ever buy a rotation. *)

require import AllCore List.

op MAIN = 0.
op RECOVERY = 1.
op FROZEN = 2.
op TMAIN = 0.
op TREC = 1.

op A : int.
axiom A_pos : 0 < A.

type kind = [ Rot | Other ].
type ev = [ Exec of int & kind | Die ].
type st = { mode : int; epoch : int; mj : int; rj : int }.

op cur (s : st) = if s.`mode = RECOVERY then TREC else TMAIN.

op acc (s : st) (e : ev) : bool =
  with e = Exec t k => s.`mode <> FROZEN /\ t = cur s /\ (t = TREC => k = Rot)
  with e = Die      => s.`mode <> FROZEN.

op eff (s : st) (e : ev) : st =
  with e = Exec t k => if k = Rot then {| mode = MAIN; epoch = s.`epoch + 1; mj = 0; rj = 0 |} else s
  with e = Die      =>
    if cur s = TMAIN
    then {| mode = if A <= s.`mj + 1 then RECOVERY else s.`mode; epoch = s.`epoch; mj = s.`mj + 1; rj = s.`rj |}
    else {| mode = if A <= s.`rj + 1 then FROZEN else s.`mode; epoch = s.`epoch; mj = s.`mj; rj = s.`rj + 1 |}.

op step (s : st) (e : ev) = if acc s e then eff s e else s.
op run (s : st) (es : ev list) = foldl step s es.
op init = {| mode = MAIN; epoch = 0; mj = 0; rj = 0 |}.

lemma recovery_only_rotates (s : st) (k : kind) : acc s (Exec TREC k) => k = Rot.
proof. by rewrite /acc => /> _ _ ->. qed.

lemma frozen_is_final (es : ev list) (s : st) : s.`mode = FROZEN => run s es = s.
proof.
elim: es => [|e es ih] h; first by rewrite /run.
rewrite /run /= -/(run (step s e) es).
have -> : step s e = s by rewrite /step; case: e => [t k|] /=; rewrite /acc h.
exact: ih.
qed.

(* the mode invariant: where the mode is, the counters show the deaths that put it there *)
op inv (s : st) = 0 <= s.`mj /\ 0 <= s.`rj /\ (s.`mode = MAIN \/ s.`mode = RECOVERY \/ s.`mode = FROZEN)
  /\ (s.`mode = RECOVERY => A <= s.`mj) /\ (s.`mode = FROZEN => A <= s.`mj /\ A <= s.`rj).

lemma inv_init : inv init.
proof. by rewrite /inv /init /MAIN /RECOVERY /FROZEN. qed.

lemma inv_step (s : st) (e : ev) : inv s => inv (step s e).
proof.
rewrite /step; case: (acc s e) => // ha; move: ha.
case: e => [t k|] /=.
- by case: k => /=; rewrite /eff /inv /MAIN /RECOVERY /FROZEN; smt().
- by rewrite /acc /eff /inv /cur /MAIN /RECOVERY /FROZEN /TMAIN /TREC; smt(A_pos).
qed.

lemma inv_run (es : ev list) (s : st) : inv s => inv (run s es).
proof.
elim: es s => [|e es ih] s hs; first by rewrite /run.
by rewrite /run /= -/(run (step s e) es); apply ih; apply inv_step.
qed.

(* in every reachable state (inv holds from init by inv_run), a track executes only in its own mode *)
lemma current_track_only (s : st) (t : int) (k : kind) :
  inv s => acc s (Exec t k) => (t = TMAIN => s.`mode = MAIN) /\ (t = TREC => s.`mode = RECOVERY).
proof. by rewrite /inv /acc /cur /TMAIN /TREC /MAIN /RECOVERY /FROZEN; smt(). qed.

lemma modes_cost_attempts (es : ev list) :
  ((run init es).`mode = RECOVERY => A <= (run init es).`mj)
  /\ ((run init es).`mode = FROZEN => A <= (run init es).`mj /\ A <= (run init es).`rj).
proof. by have := inv_run es init inv_init; rewrite /inv. qed.
