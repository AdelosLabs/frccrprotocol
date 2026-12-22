(* FR-CCR: the guard's hold and veto (docs/GUARD.md section 2), machine-checked in EasyCrypt.

   Setting. The guard of crates/frccr-core/src/guard.rs as one account sees it, transcribed from guard::classify,
   charge, hold, release and veto (20 December 2026; Call added 22 December 2026). Lamport amounts are integers; the adversary holds the everyday
   key, so it reveals whatever it likes, and it also schedules every veto and every tick of the clock.
     now          the slot. Tick n moves it forward by n > 0.
     cap          the policy's outflow cap V per window of L slots (L, the window, and T, the hold, are fixed here).
     ws, spent    the window's start and what it has paid. A window ends L slots after it starts; the next action
                  that executes opens a new one at its own slot (guard::window_now, stored only by guard::charge).
     wins         a ghost count of windows opened.
     out          a ghost total of lamports paid out.
     held, hk     the held action, if any: a payment of a lamports, or a loosening of the cap to c.
     hset         the slot it was held at; it may execute T slots later.
     hid, hvg     ghosts: which hold this is, and how many vetoes had landed when it was made.
     vg           a ghost count of vetoes.
     locked       set by a recovery or duress veto.
   Events:
     Pay a        a revealed payment of a >= 0. Inside the policy (window spending plus a within cap, and not locked;
                  while locked only a = 0 is inside) it executes and is charged. Outside it is held, unless an action
                  is already held, when the reveal fails (HoldBusy) and nothing changes.
     Call a       a revealed call to another program, bound to take at most a >= 0 of the account's lamports. It is
                  always held, whatever the window holds: the call runs with the account signing, so it can reach
                  what the account is the authority of (its tokens, authorities it holds elsewhere), which a lamport
                  count does not value (guard::walk, 22 December 2026). Executed later, it is charged a.
     SetCap c     a revealed policy change. Tightening (c <= cap) executes at once; loosening is held.
     Exec         anyone executes the held action: needs one, not locked, and hset + T <= now.
     Veto r       any veto: cancels the held action; r (the recovery key or the duress code) also locks.
                  This file is about the hold, not credentials. Which vetoes are safe to send is in frccr.spthy: a
                  main or device key vetoes with Kind::Veto, an action committed and revealed like any other, because
                  a bare reveal of its credential could be withheld and reused for another action (variant BARE_VETO,
                  attacked); the recovery key's bare veto is safe only because recovery mode never reuses an attempt
                  that was current in main mode (variant NO_SKIP, attacked).
     Tick n       time passes.

   Theorem (a) hold_safety. If the action held in s executes at the end of a schedule (the same hold: hid unchanged),
     no veto landed in between and at least T slots passed since it was held.
   Theorem (b) cap_rises_only_by_exec. The cap rises only by executing a held loosening, so by (a) only after T slots
     in which nobody holding a veto credential used it. Tightening takes effect at once (tighten_now).
   Theorem (c) bounded_loss. Across any schedule in which no held action executes (every veto holder that is watching
     vetoes within T), from a moment when the window is within the cap: the adversary pays out at most cap for every
     window opened, plus one, and windows open at most once every L slots. Locked accounts pay nothing (locked_pays_nothing).
     Since no Call executes when revealed (call_is_held), everything the adversary does with a call to another program
     waits out T and can be vetoed, so (c) is not only about lamports: nothing reaches the account's other assets
     without (a)'s T silent slots. *)

require import AllCore List.

op L : int.
axiom L_pos : 0 < L.
op T : int.
axiom T_pos : 0 < T.

type hkind = [ HPay of int | HCap of int ].
type ev = [ Pay of int | Call of int | SetCap of int | Exec | Veto of bool | Tick of int ].

type st = { now : int; cap : int; ws : int; spent : int; wins : int; out : int;
            held : bool; hk : hkind; hset : int; hid : int; hvg : int; vg : int; locked : bool }.

(* the window as of now: a window older than L has ended *)
op rolls (s : st) = s.`ws + L <= s.`now.
op wsn (s : st) = if rolls s then s.`now else s.`ws.
op spn (s : st) = if rolls s then 0 else s.`spent.
op wnn (s : st) = if rolls s then s.`wins + 1 else s.`wins.

op inside (s : st) (a : int) = if s.`locked then a = 0 else spn s + a <= s.`cap.

(* executed: charge a against the window as of now, pay it out, set the cap *)
op run_now (s : st) (a : int) (c : int) : st =
  {| now = s.`now; cap = c; ws = wsn s; spent = spn s + a; wins = wnn s; out = s.`out + a;
     held = s.`held; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked |}.

(* held: record it, nothing else (the window is not stored) *)
op hold (s : st) (k : hkind) : st =
  if s.`held then s else
  {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
     held = true; hk = k; hset = s.`now; hid = s.`hid + 1; hvg = s.`vg; vg = s.`vg; locked = s.`locked |}.

op unhold (s : st) : st =
  {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
     held = false; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked |}.

op exec_k (s : st) (k : hkind) : st =
  with k = HPay a => unhold (run_now s a s.`cap)
  with k = HCap c => unhold (run_now s 0 c).

op acc (s : st) (e : ev) : bool =
  with e = Pay a    => 0 <= a
  with e = Call a   => 0 <= a
  with e = SetCap c => 0 <= c
  with e = Exec     => s.`held /\ !s.`locked /\ s.`hset + T <= s.`now
  with e = Veto r   => true
  with e = Tick n   => 0 < n.

op eff (s : st) (e : ev) : st =
  with e = Pay a    => if inside s a then run_now s a s.`cap else hold s (HPay a)
  with e = Call a   => hold s (HPay a)
  with e = SetCap c => if c <= s.`cap then run_now s 0 c else hold s (HCap c)
  with e = Exec     => exec_k s s.`hk
  with e = Veto r   =>
    {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
       held = false; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg + 1; locked = s.`locked \/ r |}
  with e = Tick n   =>
    {| now = s.`now + n; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
       held = s.`held; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked |}.

op step (s : st) (e : ev) = if acc s e then eff s e else s.
op run (s : st) (es : ev list) = foldl step s es.

lemma run_cons (s : st) (e : ev) (es : ev list) : run s (e :: es) = run (step s e) es.
proof. by rewrite /run. qed.

(* executing the held action, whatever it is *)
lemma exec_k_fields (s : st) (k : hkind) :
  (exec_k s k).`hk = s.`hk /\ (exec_k s k).`hset = s.`hset /\ (exec_k s k).`hid = s.`hid /\ !(exec_k s k).`held
  /\ (exec_k s k).`now = s.`now /\ (exec_k s k).`vg = s.`vg /\ (exec_k s k).`locked = s.`locked.
proof. by case: k => [a|c] /=; rewrite /unhold /run_now. qed.

lemma exec_k_cap (s : st) (k : hkind) :
  (forall a, k = HPay a => (exec_k s k).`cap = s.`cap) /\ (forall c, k = HCap c => (exec_k s k).`cap = c).
proof. by case: k => [a|c] /=; rewrite /unhold /run_now. qed.

(* accepted vetoes and executions along a schedule *)
op isveto (e : ev) = with e = Pay a => false with e = Call a => false with e = SetCap c => false with e = Exec => false
                     with e = Veto r => true with e = Tick n => false.
op isexec (e : ev) = with e = Pay a => false with e = Call a => false with e = SetCap c => false with e = Exec => true
                     with e = Veto r => false with e = Tick n => false.
op cnt (p : ev -> bool) (s : st) (es : ev list) : int =
  with es = [] => 0
  with es = e :: rest => (if acc s e /\ p e then 1 else 0) + cnt p (step s e) rest.

lemma cnt_ge0 (p : ev -> bool) (es : ev list) (s : st) : 0 <= cnt p s es.
proof. by elim: es s => [|e es ih] s //=; smt(). qed.

(* the clock, the hold counter and the veto counter only go forward *)
lemma step_mono (s : st) (e : ev) :
  s.`now <= (step s e).`now /\ s.`hid <= (step s e).`hid /\ s.`vg <= (step s e).`vg.
proof.
rewrite /step; case: (acc s e) => // ha; move: ha.
case: e => [a|d|c| |b|n] /=.
- by rewrite /eff /inside /run_now /hold; case: (s.`locked) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- by rewrite /eff /run_now /hold; smt().
- by move=> _; have := exec_k_fields s s.`hk; smt().
- by rewrite /eff /=; smt().
- by rewrite /eff; smt().
qed.

lemma run_mono (es : ev list) (s : st) :
  s.`now <= (run s es).`now /\ s.`hid <= (run s es).`hid /\ s.`vg <= (run s es).`vg.
proof.
elim: es s => [|e es ih] s; first by rewrite /run.
rewrite run_cons; have := step_mono s e; have := ih (step s e); smt().
qed.

(* a step that makes no new hold keeps the held action's record, and can only clear it *)
lemma step_same_hold (s : st) (e : ev) :
  (step s e).`hid = s.`hid =>
  (step s e).`hk = s.`hk /\ (step s e).`hset = s.`hset /\ ((step s e).`held => s.`held)
  /\ (acc s e /\ (isveto e \/ isexec e) => !(step s e).`held).
proof.
rewrite /step; case: (acc s e) => ha /=; last by smt().
move: ha; case: e => [a|d|c| |b|n] /=.
- by rewrite /eff /hold /run_now; case: (inside s a) => /=; case: (s.`held) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- by rewrite /eff /hold /run_now; case: (c <= s.`cap) => /=; case: (s.`held) => /=; smt().
- by move=> _; have := exec_k_fields s s.`hk; smt().
- by rewrite /eff /=; smt().
- by rewrite /eff /=; smt().
qed.

(* Theorem (a). Once an action is held, it can only still be held, the same one, after a schedule with no veto and no
   execution; so if it executes at the end, nobody vetoed it, and the acceptance condition itself needs T slots. *)
lemma held_survives (es : ev list) (s : st) :
  (run s es).`hid = s.`hid => (run s es).`held =>
  s.`held /\ (run s es).`hk = s.`hk /\ (run s es).`hset = s.`hset /\ cnt isveto s es = 0 /\ cnt isexec s es = 0.
proof.
elim: es s => [|e es ih] s; first by rewrite /run /=.
rewrite run_cons /= => hi hh.
have [_ [h1 _]] := step_mono s e; have [_ [h2 _]] := run_mono es (step s e).
have hs : (step s e).`hid = s.`hid by smt().
have [hr1 [hr2 [hr3 hr4]]] := ih (step s e) _ hh; first by smt().
have [hk [hset [hheld hve]]] := step_same_hold s e hs.
split; first by smt().
split; first by smt().
split; first by smt().
by split; smt(cnt_ge0).
qed.

lemma hold_safety (es : ev list) (s : st) :
  (run s es).`hid = s.`hid => acc (run s es) Exec =>
  s.`held /\ cnt isveto s es = 0 /\ cnt isexec s es = 0 /\ s.`hset + T <= (run s es).`now
  /\ (run s es).`hk = s.`hk.
proof.
move=> hi ha; have hh : (run s es).`held by move: ha; rewrite /acc.
have [h1 [h2 [h3 [h4 h5]]]] := held_survives es s hi hh.
by move: ha; rewrite /acc => /> /#.
qed.

(* a call to another program never executes when revealed: it is held (or, with one already held, refused), and
   nothing is paid or charged either way *)
lemma call_is_held (s : st) (a : int) :
  0 <= a => (step s (Call a)).`out = s.`out /\ (step s (Call a)).`spent = s.`spent
  /\ (step s (Call a)).`cap = s.`cap /\ (!s.`held => (step s (Call a)).`held /\ (step s (Call a)).`hk = HPay a).
proof. by move=> h0; rewrite /step /acc /eff /hold /=; case: (s.`held) => /=; smt(). qed.

(* a veto always cancels *)
lemma veto_cancels (s : st) (r : bool) : !(step s (Veto r)).`held.
proof. by rewrite /step /acc /eff. qed.

(* Theorem (b). The cap rises only by executing a held loosening (with hold_safety: after T silent slots). *)
lemma cap_rises_only_by_exec (s : st) (e : ev) :
  s.`cap < (step s e).`cap => e = Exec /\ acc s Exec /\ s.`hk = HCap (step s e).`cap.
proof.
rewrite /step; case: (acc s e) => ha /=; last by smt().
move: ha; case: e => [a|d|c| |b|n] /=.
- by rewrite /eff /hold /run_now; case: (inside s a) => /=; case: (s.`held) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- by rewrite /eff /hold /run_now; case: (c <= s.`cap) => /=; case: (s.`held) => /=; smt().
- move=> ha; have [h1 h2] := exec_k_cap s s.`hk.
  by case: (s.`hk) h1 h2 => [a|c] h1 h2; [have := h1 a | have := h2 c]; smt().
- by rewrite /eff /=; smt().
- by rewrite /eff /=; smt().
qed.

lemma tighten_now (s : st) (c : int) : 0 <= c => c <= s.`cap => (step s (SetCap c)).`cap = c.
proof. by move=> h0 h1; rewrite /step /= h0 /= h1 /run_now. qed.

(* a locked account pays nothing: inside means a = 0, and nothing held may execute *)
lemma locked_pays_nothing (s : st) (e : ev) : s.`locked => (step s e).`out = s.`out /\ (step s e).`locked.
proof.
move=> hl; rewrite /step; case: (acc s e) => ha //=; move: ha.
case: e => [a|d|c| |b|n] /=.
- by rewrite /eff /inside hl /= /run_now /hold; case: (a = 0) => /=; case: (s.`held) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- by rewrite /eff /hold /run_now; case: (c <= s.`cap) => /=; case: (s.`held) => /=; smt().
- by rewrite hl.
- by rewrite /eff /= hl.
- by rewrite /eff /=; smt().
qed.

lemma locked_run (es : ev list) (s : st) : s.`locked => (run s es).`out = s.`out /\ (run s es).`locked.
proof.
elim: es s => [|e es ih] s hl; first by rewrite /run.
by rewrite run_cons; have [h1 h2] := locked_pays_nothing s e hl; have := ih (step s e) h2; smt().
qed.

(* Theorem (c). Relative to a starting state s0 whose window is within its cap: the potential below holds along any
   schedule with no execution of a held action. *)
op bnd (s0 s : st) =
  s.`out - s0.`out <= s0.`cap * (s.`wins - s0.`wins) + s.`spent
  /\ 0 <= s.`spent <= s0.`cap /\ s.`cap <= s0.`cap /\ s0.`wins <= s.`wins
  /\ s0.`ws + (s.`wins - s0.`wins) * L <= s.`ws /\ s.`ws <= s.`now.

lemma bnd_init (s0 : st) : 0 <= s0.`spent <= s0.`cap => s0.`ws <= s0.`now => bnd s0 s0.
proof. by rewrite /bnd => /#. qed.

lemma bnd_roll (s0 s : st) :
  bnd s0 s => rolls s =>
  s.`out - s0.`out <= s0.`cap * (s.`wins + 1 - s0.`wins) + 0 /\ s0.`ws + (s.`wins + 1 - s0.`wins) * L <= s.`now.
proof.
rewrite /bnd /rolls => /> h1 h2 h3 h4 h5 h6 h7 hr.
have -> : s0.`cap * (s.`wins + 1 - s0.`wins) = s0.`cap * (s.`wins - s0.`wins) + s0.`cap by smt(mulzDr mulzDl).
have -> : (s.`wins + 1 - s0.`wins) * L = (s.`wins - s0.`wins) * L + L by smt(mulzDr mulzDl).
smt().
qed.

lemma bnd_run_now (s0 s : st) (a c : int) :
  bnd s0 s => 0 <= a => spn s + a <= s0.`cap => c <= s0.`cap => bnd s0 (run_now s a c).
proof.
move=> hb ha hs hc; rewrite /run_now /bnd /=.
case: (rolls s) => hr.
- have [r1 r2] := bnd_roll s0 s hb hr.
  rewrite /wsn /spn /wnn hr /=; move: hb hs; rewrite /bnd /spn hr /=; smt().
- rewrite /wsn /spn /wnn hr /=; move: hb hs; rewrite /bnd /spn hr /=; smt().
qed.

lemma bnd_step (s0 s : st) (e : ev) :
  bnd s0 s => !(acc s e /\ isexec e) => bnd s0 (step s e).
proof.
move=> hb hx; rewrite /step; case: (acc s e) => ha //=.
case: e hx ha => [a|d|c| |b|n] hx ha /=.
- case: (inside s a) => hin.
  + have h0 : 0 <= a by move: ha => /=.
    have hsp : spn s + a <= s0.`cap.
    + by move: hin hb; rewrite /inside /bnd /spn; case: (s.`locked) => /= hl; smt().
    have hcap : s.`cap <= s0.`cap by move: hb; rewrite /bnd => /> /#.
    by apply (bnd_run_now s0 s a s.`cap).
  + rewrite /hold; case: (s.`held) => //=; move: hb; rewrite /bnd => /> /#.
- by rewrite /eff /hold; case: (s.`held) => //=; move: hb; rewrite /bnd => /> /#.
- case: (c <= s.`cap) => hc.
  + have hsp : spn s + 0 <= s0.`cap by move: hb; rewrite /bnd /spn => /> /#.
    have hc0 : c <= s0.`cap by move: hb; rewrite /bnd => /> /#.
    by apply (bnd_run_now s0 s 0 c hb).
  + rewrite /hold; case: (s.`held) => //=; move: hb; rewrite /bnd => /> /#.
- by move: hx; rewrite /isexec ha.
- by rewrite /eff; move: hb; rewrite /bnd => /> /#.
- by rewrite /eff; move: hb; rewrite /bnd => /> /#.
qed.

lemma bnd_run (es : ev list) (s0 s : st) :
  bnd s0 s => cnt isexec s es = 0 => bnd s0 (run s es).
proof.
elim: es s => [|e es ih] s hb; first by rewrite /run.
rewrite run_cons /= => hc.
have h1 : !(acc s e /\ isexec e) by smt(cnt_ge0).
have h2 : cnt isexec (step s e) es = 0 by smt(cnt_ge0).
exact: ih (step s e) (bnd_step s0 s e hb h1) h2.
qed.

lemma bounded_loss (es : ev list) (s0 : st) :
  0 <= s0.`spent <= s0.`cap => s0.`ws <= s0.`now => cnt isexec s0 es = 0 =>
  (run s0 es).`out - s0.`out <= s0.`cap * ((run s0 es).`wins - s0.`wins + 1)
  /\ ((run s0 es).`wins - s0.`wins) * L <= (run s0 es).`now - s0.`ws.
proof.
move=> h1 h2 h3; have := bnd_run es s0 s0 (bnd_init s0 h1 h2) h3; rewrite /bnd => /> b1 b2 b3 b4 b5 b6 b7.
have -> : s0.`cap * ((run s0 es).`wins - s0.`wins + 1) = s0.`cap * ((run s0 es).`wins - s0.`wins) + s0.`cap by smt(mulzDr mulzDl).
smt().
qed.
