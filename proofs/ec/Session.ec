(* FR-CCR: session keys, revocation and rotation as a state machine, machine-checked in EasyCrypt (A4 parts 3 and 4).

   Setting. The vault's session fields and the instructions that touch them, transcribed from programs/frccr/src/lib.rs
   (13 December 2026):
     Grant sc k x c  an executed owner action SessionGrant (sc = 0, SCHEME_ED25519) or SessionGrantFalcon (sc = 1,
                     SCHEME_FALCON512) for key k: the session becomes (sc, key k, expires x, cap c, spent 0); seq is kept
                     (field ctr below; seq is an EasyCrypt keyword). Keys are abstract integers, 0 standing for the
                     all-zero key.
     Revoke          an executed SessionRevoke: Session::ended(seq), i.e. every field zero (key zero, scheme 0) but seq.
     Rotate          an executed Rotate: the same reset (new keys end any session granted under the old ones).
     XferEd t l      session_transfer at slot t of l lamports: needs scheme 0, key non-zero, t <= expiry, spent + l <= cap.
     XferFal t q l   session_transfer_falcon at slot t with counter q: needs scheme 1, key non-zero, t <= expiry,
                     q = seq, spent + l <= cap; then seq = q + 1.
   An ended session has scheme 0, the Ed25519 value: what stops it is the zero key, which both transfers refuse.
   (A first version of this file took scheme 0 for "no session"; the cross-check client/test/session-model.mjs,
   which drives the program itself, caught the mismatch on 13 December.) The program also refuses transfers from a
   frozen vault; leaving that out only gives the adversary more.
   A refused instruction changes nothing (the transaction fails). Lamports are u64, so amounts are non-negative and a
   sum past 2^64 - 1 is refused by checked_add; with cap < 2^64 that refusal is implied by spent + l <= cap.

   Signatures are not modelled: every transfer the rules allow is allowed, whoever sends it. The adversary therefore
   holds every session key, Ed25519 and Falcon alike, and the results below need no assumption on either scheme. Grants,
   revokes and rotations are owner actions, so which of them execute is protocol_bound's business (A4 part 1); here
   the adversary may schedule any list of events at all, those included.

   Theorem (outflow_bound). Over any sequence of events from a fresh (or migrated) vault, the lamports moved by session
   transfers never exceed the sum of the caps of the grants that executed.
   Lemma (revoked_spends_nothing). After a revoke or a rotation, no transfer moves anything until the next grant.
   Lemma (accepted_before_expiry). A transfer executes only at or before its grant's expiry slot.
   Lemma (falcon_no_replay). A Falcon counter value is accepted at most once over the vault's whole life. *)

require import AllCore List.

type st = { scheme : int; key : int; expiry : int; cap : int; spent : int; ctr : int; out : int; granted : int }.
(* out and granted are ghost fields: lamports moved by session transfers, and the sum of granted caps *)

type ev = [ Grant of int & int & int & int | Revoke | Rotate | XferEd of int & int | XferFal of int & int & int ].

op ED = 0.
op FAL = 1.

op init = {| scheme = 0; key = 0; expiry = 0; cap = 0; spent = 0; ctr = 0; out = 0; granted = 0 |}.
op ended (s : st) = {| scheme = 0; key = 0; expiry = 0; cap = 0; spent = 0; ctr = s.`ctr; out = s.`out; granted = s.`granted |}.

op acc (s : st) (e : ev) : bool =
  with e = Grant sc k x c => (sc = ED \/ sc = FAL) /\ 0 <= c
  with e = Revoke         => true
  with e = Rotate         => true
  with e = XferEd t l     => s.`scheme = ED /\ s.`key <> 0 /\ t <= s.`expiry /\ 0 <= l /\ s.`spent + l <= s.`cap
  with e = XferFal t q l  => s.`scheme = FAL /\ s.`key <> 0 /\ t <= s.`expiry /\ q = s.`ctr /\ 0 <= l /\ s.`spent + l <= s.`cap.

op eff (s : st) (e : ev) : st =
  with e = Grant sc k x c => {| scheme = sc; key = k; expiry = x; cap = c; spent = 0; ctr = s.`ctr; out = s.`out; granted = s.`granted + c |}
  with e = Revoke         => ended s
  with e = Rotate         => ended s
  with e = XferEd t l     => {| scheme = s.`scheme; key = s.`key; expiry = s.`expiry; cap = s.`cap; spent = s.`spent + l; ctr = s.`ctr; out = s.`out + l; granted = s.`granted |}
  with e = XferFal t q l  => {| scheme = s.`scheme; key = s.`key; expiry = s.`expiry; cap = s.`cap; spent = s.`spent + l; ctr = q + 1; out = s.`out + l; granted = s.`granted |}.

op step (s : st) (e : ev) = if acc s e then eff s e else s.
op run (s : st) (es : ev list) = foldl step s es.

(* ---- the outflow bound ---- *)

op inv (s : st) = 0 <= s.`spent <= s.`cap /\ s.`out + (s.`cap - s.`spent) <= s.`granted.

lemma inv_init : inv init.
proof. by rewrite /inv /init. qed.

lemma inv_step (s : st) (e : ev) : inv s => inv (step s e).
proof.
rewrite /step; case: (acc s e) => // ha; move: ha.
by case: e => [sc k x c||| t l | t q l] /=; rewrite /inv /acc /eff /ended /= /#.
qed.

lemma inv_run (es : ev list) (s : st) : inv s => inv (run s es).
proof.
elim: es s => [|e es ih] s hs; first by rewrite /run.
by rewrite /run /= -/(run (step s e) es); apply ih; apply inv_step.
qed.

lemma outflow_bound (es : ev list) : (run init es).`out <= (run init es).`granted.
proof. by have := inv_run es init inv_init; rewrite /inv /#. qed.

(* ---- revocation and rotation ---- *)

op no_grant (es : ev list) = all (fun e => !(exists sc k x c, e = Grant sc k x c)) es.

lemma ended_stays (es : ev list) (s : st) :
  s.`key = 0 => no_grant es => (run s es).`key = 0 /\ (run s es).`out = s.`out.
proof.
elim: es s => [|e es ih] s h0 hng; first by rewrite /run.
move: hng; rewrite /no_grant /= => -[hg hng].
rewrite /run /= -/(run (step s e) es).
have [h1 h2] : (step s e).`key = 0 /\ (step s e).`out = s.`out.
- move: hg; rewrite /step; case: e => [sc k x c||| t l | t q l] /=.
  + move => h; have // : false; apply h; by exists sc k x c.
  + by rewrite /acc /eff /ended.
  + by rewrite /acc /eff /ended.
  + by rewrite /acc h0.
  + by rewrite /acc h0.
by rewrite -h2; apply ih.
qed.

lemma revoked_spends_nothing (es : ev list) (s : st) (r : ev) :
  (r = Revoke \/ r = Rotate) => no_grant es => (run (step s r) es).`out = s.`out.
proof.
move => hr hng.
have [h0 hout] : (step s r).`key = 0 /\ (step s r).`out = s.`out.
- by case: hr => ->; rewrite /step /acc /= /eff /ended.
by have [_ ->] := ended_stays es (step s r) h0 hng.
qed.

(* ---- expiry ---- *)

lemma accepted_before_expiry (s : st) (t l q : int) :
  (acc s (XferEd t l) => t <= s.`expiry) /\ (acc s (XferFal t q l) => t <= s.`expiry).
proof. by rewrite /acc. qed.

(* ---- Falcon counters never replay ---- *)

lemma ctr_mono_step (s : st) (e : ev) : s.`ctr <= (step s e).`ctr.
proof. by rewrite /step; case: (acc s e) => // ha; move: ha; case: e => [sc k x c||| t l | t q l] /=; rewrite /acc /eff /ended /= /#. qed.

lemma ctr_mono (es : ev list) (s : st) : s.`ctr <= (run s es).`ctr.
proof.
elim: es s => [|e es ih] s; first by rewrite /run.
rewrite /run /= -/(run (step s e) es).
by have := ctr_mono_step s e; have := ih (step s e); smt().
qed.

lemma falcon_no_replay (s : st) (t q l t' l' : int) (es : ev list) :
  acc s (XferFal t q l) => !acc (run (step s (XferFal t q l)) es) (XferFal t' q l').
proof.
move => ha; have hs : (step s (XferFal t q l)).`ctr = q + 1 by rewrite /step ha /eff.
have := ctr_mono es (step s (XferFal t q l)); rewrite hs /acc /#.
qed.
