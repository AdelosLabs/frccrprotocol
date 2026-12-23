(* FR-CCR: the guard's hold and veto (docs/GUARD.md sections 2 and 8), machine-checked in EasyCrypt.

   Setting. The guard of crates/frccr-core/src/guard.rs as one account sees it, transcribed from guard::classify,
   charge, hold, release and veto (20 December 2026; Call added 22 December; the account snapshots and the precise
   call rule, CallIn, 23 December). Lamport amounts are integers; the adversary holds the everyday key, so it reveals
   whatever it likes, and it also schedules every veto and every tick of the clock.
     now          the slot. Tick n moves it forward by n > 0.
     cap          the policy's outflow cap V per window of L slots (L, the window, and T, the hold, are fixed here).
     ws, spent    the window's start and what it has paid. A window ends L slots after it starts; the next action
                  that executes opens a new one at its own slot (guard::window_now, stored only by guard::charge).
     wins         a ghost count of windows opened.
     out          a ghost total of value paid out: lamports, and wrapped SOL counted as lamports.
     held, hk     the held action, if any: a payment of a lamports, a loosening of the cap to c, or a call.
     hset         the slot it was held at; it may execute T slots later.
     hid, hvg     ghosts: which hold this is, and how many vetoes had landed when it was made.
     vg           a ghost count of vetoes.
     locked       set by a recovery or duress veto.
     ca           the account snapshots: for every account address (an integer here), what the guard's snapshot reads
                  from it (guard::Snap). own: the vault's key is in the account's data, so the vault may be an
                  authority of it (its owner, delegate or close authority); clean: it carries no delegate and no close
                  authority but the vault's; nat: a wrapped SOL account; rest: every other byte of the account but
                  the amount, as one value; amt: the amount.
     wdrop        a ghost total of what wrapped SOL accounts the vault controls lost to calls that ran at once.
   Events:
     Pay a        a revealed payment of a >= 0. Inside the policy (window spending plus a within cap, and not locked;
                  while locked only a = 0 is inside) it executes and is charged. Outside it is held, unless an action
                  is already held, when the reveal fails (HoldBusy) and nothing changes.
     Call a       a revealed call to another program that the snapshot cannot clear (guard::snapshot gives None: an
                  account the call is passed is owned by a program that is neither System, SPL Token, Token-2022 nor
                  on the allow list, or holds the vault's key where the guard cannot follow it). It is always held.
                  Executed later, it is charged a, its bound.
     CallIn a ids bd f
                  a revealed call that the snapshot clears: ids are the accounts it is passed, bd i the drop the
                  action's bound allows on wrapped SOL account i, and a, what it is charged, is at least the sum of bd
                  over ids. f is what the accounts hold after the call: the adversary picks it, with no limit on the
                  accounts the vault holds no authority of (not own), and the runtime keeps every account the call
                  is not passed as it was (upd). Not locked and inside the window: it runs, and the program checks the
                  snapshot afterwards (guard::after): an account the vault controlled keeps every byte but the amount,
                  a token amount does not fall, a wrapped SOL amount falls by at most bd i, and an account that comes
                  under the vault's key carries no foreign delegate or close authority. If the check fails the
                  transaction fails and nothing changes. Otherwise (locked, or over the window) it is held, and
                  executed later it is charged a and does whatever f says.
     SetCap c     a revealed policy change. Tightening (c <= cap) executes at once; loosening is held.
     Exec         anyone executes the held action: needs one, not locked, and hset + T <= now.
     Veto r       any veto: cancels the held action; r (the recovery key or the duress code) also locks.
                  This file is about the hold, not credentials. Which vetoes are safe to send is in frccr.spthy: a
                  main or device key vetoes with Kind::Veto, an action committed and revealed like any other, because
                  a bare reveal of its credential could be withheld and reused for another action (variant BARE_VETO,
                  attacked); the recovery key's bare veto is safe only because recovery mode never reuses an attempt
                  that was current in main mode (variant NO_SKIP, attacked).
     Tick n       time passes.

   What the snapshot rests on. The model takes own as given. guard::snapshot sets it when the vault's 32-byte key
   appears anywhere in the account's data, and gives None (Call, held) for a System account or an allow-listed
   program's account that holds it, and for any SPL Token or Token-2022 account holding it that is not a plain token
   account (a mint, a multisig). So an account the vault holds an authority of is own, under one assumption, which
   putting a program on the allow list states: the program recognises the vault's signature only through keys
   stored in accounts it is passed, never through an address derived from the vault (docs/GUARD.md section 8).
   System, SPL Token and Token-2022 meet it by their code. The runtime gives the rest: a call reaches only the
   accounts it is passed, and no program but FR-CCR can debit the vault, which FR-CCR owns, so value leaves the vault
   through a call only as tokens.

   Theorem (a) hold_safety. If the action held in s executes at the end of a schedule (the same hold: hid unchanged),
     no veto landed in between and at least T slots passed since it was held.
   Theorem (b) cap_rises_only_by_exec. The cap rises only by executing a held loosening, so by (a) only after T slots
     in which nobody holding a veto credential used it. Tightening takes effect at once (tighten_now).
   Theorem (c) bounded_loss. Across any schedule in which no held action executes (every veto holder that is watching
     vetoes within T), from a moment when the window is within the cap: the adversary pays out at most cap for every
     window opened, plus one, and windows open at most once every L slots. Locked accounts pay nothing (locked_pays_nothing).
   Theorem (d) assets_only_by_exec. Across the same schedules, every account the vault controlled at the start is still
     the vault's, keeps every byte but its amount, and its token amount has not fallen; only wrapped SOL may fall.
     new_holdings_clean: an account that comes under the vault's key meanwhile carries no foreign authority.
     wsol_charged: what the controlled wrapped SOL lost is within what was charged against the window, so (c) bounds
     it together with the lamports. With (a): nothing the vault controls changes, beyond the window's value, without
     T silent slots.
   Scope of (d): "controlled" means an account that stores the vault's key. Value a program holds at an address it
   derives from the vault's key (an escrow or staking deposit) is outside this model. The program keeps it out by
   clearing a call only when every program it names or is passed is System, a token program or on the allow list
   (guard::snapshot), and the allow list's stated assumption is that those programs recognise the vault only through
   stored keys. *)

require import AllCore List.

op L : int.
axiom L_pos : 0 < L.
op T : int.
axiom T_pos : 0 < T.

type acct = { own : bool; clean : bool; nat : bool; rest : int; amt : int }.

type hkind = [ HPay of int | HCap of int | HCall of int & int list & (int -> acct) ].
type ev = [ Pay of int | Call of int | CallIn of int & int list & (int -> int) & (int -> acct)
          | SetCap of int | Exec | Veto of bool | Tick of int ].

type st = { now : int; cap : int; ws : int; spent : int; wins : int; out : int;
            held : bool; hk : hkind; hset : int; hid : int; hvg : int; vg : int; locked : bool;
            ca : int -> acct; wdrop : int }.

(* the window as of now: a window older than L has ended *)
op rolls (s : st) = s.`ws + L <= s.`now.
op wsn (s : st) = if rolls s then s.`now else s.`ws.
op spn (s : st) = if rolls s then 0 else s.`spent.
op wnn (s : st) = if rolls s then s.`wins + 1 else s.`wins.

op inside (s : st) (a : int) = if s.`locked then a = 0 else spn s + a <= s.`cap.

(* executed: charge a against the window as of now, pay it out, set the cap *)
op run_now (s : st) (a : int) (c : int) : st =
  {| now = s.`now; cap = c; ws = wsn s; spent = spn s + a; wins = wnn s; out = s.`out + a;
     held = s.`held; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked;
     ca = s.`ca; wdrop = s.`wdrop |}.

(* the accounts after a call: the call's values on the accounts it is passed, the rest unchanged *)
op upd (c : int -> acct) (ids : int list) (f : int -> acct) = fun i => if i \in ids then f i else c i.

op with_ca (s : st) (c : int -> acct) (w : int) : st =
  {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
     held = s.`held; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked;
     ca = c; wdrop = w |}.

(* what a controlled wrapped SOL account lost *)
op dr (s : st) (f : int -> acct) (i : int) =
  if (s.`ca i).`own /\ (s.`ca i).`nat then max 0 ((s.`ca i).`amt - (f i).`amt) else 0.

(* guard::after: the check after a cleared call ran *)
op post (s : st) (ids : int list) (bd : int -> int) (f : int -> acct) =
  forall i, i \in ids =>
    ((s.`ca i).`own => (f i).`own /\ (f i).`clean = (s.`ca i).`clean /\ (f i).`nat = (s.`ca i).`nat
                       /\ (f i).`rest = (s.`ca i).`rest
                       /\ ((s.`ca i).`nat => (s.`ca i).`amt - bd i <= (f i).`amt)
                       /\ (!(s.`ca i).`nat => (s.`ca i).`amt <= (f i).`amt))
    /\ (!(s.`ca i).`own => (f i).`own => (f i).`clean).

(* a cleared call that runs at once *)
op run_call (s : st) (a : int) (ids : int list) (f : int -> acct) : st =
  with_ca (run_now s a s.`cap) (upd s.`ca ids f) (s.`wdrop + sumz (map (dr s f) ids)).

(* held: record it, nothing else (the window is not stored) *)
op hold (s : st) (k : hkind) : st =
  if s.`held then s else
  {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
     held = true; hk = k; hset = s.`now; hid = s.`hid + 1; hvg = s.`vg; vg = s.`vg; locked = s.`locked;
     ca = s.`ca; wdrop = s.`wdrop |}.

op unhold (s : st) : st =
  {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
     held = false; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked;
     ca = s.`ca; wdrop = s.`wdrop |}.

op exec_k (s : st) (k : hkind) : st =
  with k = HPay a => unhold (run_now s a s.`cap)
  with k = HCap c => unhold (run_now s 0 c)
  with k = HCall a ids f => unhold (with_ca (run_now s a s.`cap) (upd s.`ca ids f) s.`wdrop).

op callin_ok (a : int) (ids : int list) (bd : int -> int) = 0 <= a /\ (forall i, 0 <= bd i) /\ sumz (map bd ids) <= a.

op acc (s : st) (e : ev) : bool =
  with e = Pay a    => 0 <= a
  with e = Call a   => 0 <= a
  with e = CallIn a ids bd f => callin_ok a ids bd
  with e = SetCap c => 0 <= c
  with e = Exec     => s.`held /\ !s.`locked /\ s.`hset + T <= s.`now
  with e = Veto r   => true
  with e = Tick n   => 0 < n.

(* a cleared call: runs (and is checked) inside the window, held otherwise *)
op eff_in (s : st) (a : int) (ids : int list) (bd : int -> int) (f : int -> acct) : st =
  if !s.`locked /\ spn s + a <= s.`cap then (if post s ids bd f then run_call s a ids f else s)
  else hold s (HCall a ids f).

op eff (s : st) (e : ev) : st =
  with e = Pay a    => if inside s a then run_now s a s.`cap else hold s (HPay a)
  with e = Call a   => hold s (HPay a)
  with e = CallIn a ids bd f => eff_in s a ids bd f
  with e = SetCap c => if c <= s.`cap then run_now s 0 c else hold s (HCap c)
  with e = Exec     => exec_k s s.`hk
  with e = Veto r   =>
    {| now = s.`now; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
       held = false; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg + 1; locked = s.`locked \/ r;
       ca = s.`ca; wdrop = s.`wdrop |}
  with e = Tick n   =>
    {| now = s.`now + n; cap = s.`cap; ws = s.`ws; spent = s.`spent; wins = s.`wins; out = s.`out;
       held = s.`held; hk = s.`hk; hset = s.`hset; hid = s.`hid; hvg = s.`hvg; vg = s.`vg; locked = s.`locked;
       ca = s.`ca; wdrop = s.`wdrop |}.

op step (s : st) (e : ev) = if acc s e then eff s e else s.
op run (s : st) (es : ev list) = foldl step s es.

lemma run_cons (s : st) (e : ev) (es : ev list) : run s (e :: es) = run (step s e) es.
proof. by rewrite /run. qed.

(* a cleared call, run, refused or held: what it keeps *)
lemma eff_in_cases (s : st) (a : int) (ids : int list) (bd : int -> int) (f : int -> acct) :
  (!s.`locked /\ spn s + a <= s.`cap /\ post s ids bd f /\ eff_in s a ids bd f = run_call s a ids f)
  \/ eff_in s a ids bd f = s
  \/ (!s.`held /\ eff_in s a ids bd f = hold s (HCall a ids f)).
proof.
rewrite /eff_in; case: (!s.`locked /\ spn s + a <= s.`cap) => hin /=.
- by case: (post s ids bd f) => hp /=; smt().
- by rewrite /hold; case: (s.`held) => /=.
qed.

lemma run_call_fields (s : st) (a : int) (ids : int list) (f : int -> acct) :
  (run_call s a ids f).`now = s.`now /\ (run_call s a ids f).`cap = s.`cap /\ (run_call s a ids f).`ws = wsn s
  /\ (run_call s a ids f).`spent = spn s + a /\ (run_call s a ids f).`wins = wnn s
  /\ (run_call s a ids f).`out = s.`out + a /\ (run_call s a ids f).`held = s.`held
  /\ (run_call s a ids f).`hk = s.`hk /\ (run_call s a ids f).`hset = s.`hset /\ (run_call s a ids f).`hid = s.`hid
  /\ (run_call s a ids f).`vg = s.`vg /\ (run_call s a ids f).`locked = s.`locked.
proof. by rewrite /run_call /with_ca /run_now. qed.

lemma hold_fields (s : st) (k : hkind) :
  (hold s k).`now = s.`now /\ (hold s k).`cap = s.`cap /\ (hold s k).`out = s.`out /\ (hold s k).`vg = s.`vg
  /\ (hold s k).`locked = s.`locked /\ (hold s k).`ca = s.`ca /\ (hold s k).`wdrop = s.`wdrop
  /\ s.`hid <= (hold s k).`hid /\ ((hold s k).`hid = s.`hid => hold s k = s) /\ ((hold s k).`held => true).
proof. by rewrite /hold; case: (s.`held) => /=; smt(). qed.

(* executing the held action, whatever it is *)
lemma exec_k_fields (s : st) (k : hkind) :
  (exec_k s k).`hk = s.`hk /\ (exec_k s k).`hset = s.`hset /\ (exec_k s k).`hid = s.`hid /\ !(exec_k s k).`held
  /\ (exec_k s k).`now = s.`now /\ (exec_k s k).`vg = s.`vg /\ (exec_k s k).`locked = s.`locked.
proof. by case: k => [a|c|a ids f] /=; rewrite /unhold /run_now /with_ca. qed.

lemma exec_k_cap (s : st) (k : hkind) :
  (forall a, k = HPay a => (exec_k s k).`cap = s.`cap) /\ (forall c, k = HCap c => (exec_k s k).`cap = c)
  /\ (forall a ids f, k = HCall a ids f => (exec_k s k).`cap = s.`cap).
proof. by case: k => [a|c|a ids f] /=; rewrite /unhold /run_now /with_ca. qed.

(* accepted vetoes and executions along a schedule *)
op isveto (e : ev) = with e = Pay a => false with e = Call a => false with e = CallIn a ids bd f => false
                     with e = SetCap c => false with e = Exec => false with e = Veto r => true with e = Tick n => false.
op isexec (e : ev) = with e = Pay a => false with e = Call a => false with e = CallIn a ids bd f => false
                     with e = SetCap c => false with e = Exec => true with e = Veto r => false with e = Tick n => false.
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
case: e => [a|d|a ids bd f|c| |b|n] /=.
- by rewrite /eff /inside /run_now /hold; case: (s.`locked) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- move=> _; have := run_call_fields s a ids f; have := hold_fields s (HCall a ids f).
  by case: (eff_in_cases s a ids bd f) => [|[|]] /> /#.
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
move: ha; case: e => [a|d|a ids bd f|c| |b|n] /=.
- by rewrite /eff /hold /run_now; case: (inside s a) => /=; case: (s.`held) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- move=> _; have := run_call_fields s a ids f; have := hold_fields s (HCall a ids f).
  by case: (eff_in_cases s a ids bd f) => [|[|]] /> /#.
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

(* a call the snapshot cannot clear never executes when revealed: it is held (or, with one already held, refused),
   and nothing is paid, charged or changed either way *)
lemma call_is_held (s : st) (a : int) :
  0 <= a => (step s (Call a)).`out = s.`out /\ (step s (Call a)).`spent = s.`spent /\ (step s (Call a)).`ca = s.`ca
  /\ (step s (Call a)).`cap = s.`cap /\ (!s.`held => (step s (Call a)).`held /\ (step s (Call a)).`hk = HPay a).
proof. by move=> h0; rewrite /step /acc /eff /hold /=; case: (s.`held) => /=; smt(). qed.

(* a cleared call on a locked account is held like any other: nothing paid, nothing changed *)
lemma callin_locked_is_held (s : st) (a : int) (ids : int list) (bd : int -> int) (f : int -> acct) :
  s.`locked => (step s (CallIn a ids bd f)).`out = s.`out /\ (step s (CallIn a ids bd f)).`ca = s.`ca.
proof.
move=> hl; rewrite /step; case: (acc s (CallIn a ids bd f)) => _ //=.
by rewrite /eff_in hl /= /hold; case: (s.`held).
qed.

(* a veto always cancels *)
lemma veto_cancels (s : st) (r : bool) : !(step s (Veto r)).`held.
proof. by rewrite /step /acc /eff. qed.

(* Theorem (b). The cap rises only by executing a held loosening (with hold_safety: after T silent slots). *)
lemma cap_rises_only_by_exec (s : st) (e : ev) :
  s.`cap < (step s e).`cap => e = Exec /\ acc s Exec /\ s.`hk = HCap (step s e).`cap.
proof.
rewrite /step; case: (acc s e) => ha /=; last by smt().
move: ha; case: e => [a|d|a ids bd f|c| |b|n] /=.
- by rewrite /eff /hold /run_now; case: (inside s a) => /=; case: (s.`held) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- move=> _; have := run_call_fields s a ids f; have := hold_fields s (HCall a ids f).
  by case: (eff_in_cases s a ids bd f) => [|[|]] /> /#.
- by rewrite /eff /hold /run_now; case: (c <= s.`cap) => /=; case: (s.`held) => /=; smt().
- move=> ha; have [h1 [h2 h3]] := exec_k_cap s s.`hk.
  by case: (s.`hk) h1 h2 h3 => [a|c|a ids f] h1 h2 h3; [have := h1 a | have := h2 c | have := h3 a ids f]; smt().
- by rewrite /eff /=; smt().
- by rewrite /eff /=; smt().
qed.

lemma tighten_now (s : st) (c : int) : 0 <= c => c <= s.`cap => (step s (SetCap c)).`cap = c.
proof. by move=> h0 h1; rewrite /step /= h0 /= h1 /run_now. qed.

(* a locked account pays nothing: inside means a = 0, cleared calls are held, and nothing held may execute *)
lemma locked_pays_nothing (s : st) (e : ev) : s.`locked => (step s e).`out = s.`out /\ (step s e).`locked.
proof.
move=> hl; rewrite /step; case: (acc s e) => ha //=; move: ha.
case: e => [a|d|a ids bd f|c| |b|n] /=.
- by rewrite /eff /inside hl /= /run_now /hold; case: (a = 0) => /=; case: (s.`held) => /=; smt().
- by rewrite /eff /hold; case: (s.`held) => /=; smt().
- by move=> _; rewrite /eff_in hl /= /hold; case: (s.`held) => /=; smt().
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

lemma bnd_with_ca (s0 s : st) (c : int -> acct) (w : int) : bnd s0 s => bnd s0 (with_ca s c w).
proof. by rewrite /bnd /with_ca. qed.

lemma bnd_hold (s0 s : st) (k : hkind) : bnd s0 s => bnd s0 (hold s k).
proof. by rewrite /hold; case: (s.`held) => //=; rewrite /bnd => /> /#. qed.

lemma bnd_step (s0 s : st) (e : ev) :
  bnd s0 s => !(acc s e /\ isexec e) => bnd s0 (step s e).
proof.
move=> hb hx; rewrite /step; case: (acc s e) => ha //=.
case: e hx ha => [a|d|a ids bd f|c| |b|n] hx ha /=.
- case: (inside s a) => hin.
  + have h0 : 0 <= a by move: ha => /=.
    have hsp : spn s + a <= s0.`cap.
    + by move: hin hb; rewrite /inside /bnd /spn; case: (s.`locked) => /= hl; smt().
    have hcap : s.`cap <= s0.`cap by move: hb; rewrite /bnd => /> /#.
    by apply (bnd_run_now s0 s a s.`cap).
  + by apply bnd_hold.
- by apply bnd_hold.
- case: (eff_in_cases s a ids bd f) => [[hl [hs [hp ->]]] | [-> // | [_ ->]]]; last by apply bnd_hold.
  have h0 : 0 <= a by move: ha; rewrite /acc /callin_ok => /> /#.
  have hcap : s.`cap <= s0.`cap by move: hb; rewrite /bnd => /> /#.
  have hsp : spn s + a <= s0.`cap by smt().
  by rewrite /run_call; apply bnd_with_ca; apply (bnd_run_now s0 s a s.`cap).
- case: (c <= s.`cap) => hc.
  + have hsp : spn s + 0 <= s0.`cap by move: hb; rewrite /bnd /spn => /> /#.
    have hc0 : c <= s0.`cap by move: hb; rewrite /bnd => /> /#.
    by apply (bnd_run_now s0 s 0 c hb).
  + by apply bnd_hold.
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

(* Theorem (d). The accounts the vault controls, relative to a starting state s0. *)

(* only a cleared call that runs, or an executed hold, changes the accounts or wdrop *)
lemma step_ca (s : st) (e : ev) :
  !(acc s e /\ isexec e) =>
  ((step s e).`ca = s.`ca /\ (step s e).`wdrop = s.`wdrop)
  \/ (exists a ids bd f, acc s (CallIn a ids bd f) /\ post s ids bd f /\ step s e = run_call s a ids f).
proof.
move=> hx; rewrite /step; case: (acc s e) => ha //=.
case: e hx ha => [a|d|a ids bd f|c| |b|n] hx ha /=.
- by left; rewrite /inside /run_now /hold; case: (s.`locked) => /=; [case: (a = 0) | case: (spn s + a <= s.`cap)] => /=;
     case: (s.`held).
- by left; rewrite /hold; case: (s.`held).
- case: (eff_in_cases s a ids bd f) => [[hl [hs [hp ->]]] | [-> // | [_ ->]]].
  + by right; exists a ids bd f; smt().
  + by left; have := hold_fields s (HCall a ids f); smt().
- by left; rewrite /run_now /hold; case: (c <= s.`cap) => /=; case: (s.`held).
- by move: hx; rewrite /isexec ha.
- by rewrite /eff /= /#.
- by rewrite /eff /= /#.
qed.

op keep (s0 s : st) = forall i, (s0.`ca i).`own =>
  (s.`ca i).`own /\ (s.`ca i).`clean = (s0.`ca i).`clean /\ (s.`ca i).`nat = (s0.`ca i).`nat
  /\ (s.`ca i).`rest = (s0.`ca i).`rest /\ ((s0.`ca i).`nat \/ (s0.`ca i).`amt <= (s.`ca i).`amt).

op fresh (s0 s : st) = forall i, (s.`ca i).`own => (s0.`ca i).`own \/ (s.`ca i).`clean.

lemma keep_init (s0 : st) : keep s0 s0.
proof. by rewrite /keep => /#. qed.

lemma fresh_init (s0 : st) : fresh s0 s0.
proof. by rewrite /fresh => /#. qed.

lemma keep_step (s0 s : st) (e : ev) : keep s0 s => !(acc s e /\ isexec e) => keep s0 (step s e).
proof.
move=> hk hx; case: (step_ca s e hx) => [[hc _] | [a ids bd f [ha [hp ->]]]]; first by move: hk; rewrite /keep hc.
rewrite /keep /run_call /with_ca /upd /= => i hi.
have [k1 [k2 [k3 [k4 k5]]]] := hk i hi.
case: (i \in ids) => hin /=; last by smt().
have [p1 _] := hp i hin; have [q1 [q2 [q3 [q4 [q5 q6]]]]] := p1 k1.
smt().
qed.

lemma fresh_step (s0 s : st) (e : ev) : fresh s0 s => !(acc s e /\ isexec e) => fresh s0 (step s e).
proof.
move=> hf hx; case: (step_ca s e hx) => [[hc _] | [a ids bd f [ha [hp ->]]]]; first by move: hf; rewrite /fresh hc.
rewrite /fresh /run_call /with_ca /upd /= => i.
case: (i \in ids) => hin /=; last by apply hf.
move=> ho; have [p1 p2] := hp i hin.
case: ((s.`ca i).`own) => hs.
- by have [q1 [q2 _]] := p1 hs; have := hf i hs; smt().
- by right; apply (p2 hs ho).
qed.

lemma keep_run (es : ev list) (s0 s : st) :
  keep s0 s => fresh s0 s => cnt isexec s es = 0 => keep s0 (run s es) /\ fresh s0 (run s es).
proof.
elim: es s => [|e es ih] s hk hf; first by rewrite /run.
rewrite run_cons /= => hc.
have h1 : !(acc s e /\ isexec e) by smt(cnt_ge0).
have h2 : cnt isexec (step s e) es = 0 by smt(cnt_ge0).
exact: ih (step s e) (keep_step s0 s e hk h1) (fresh_step s0 s e hf h1) h2.
qed.

lemma assets_only_by_exec (es : ev list) (s0 : st) (i : int) :
  cnt isexec s0 es = 0 => (s0.`ca i).`own =>
  ((run s0 es).`ca i).`own /\ ((run s0 es).`ca i).`rest = (s0.`ca i).`rest
  /\ ((run s0 es).`ca i).`clean = (s0.`ca i).`clean
  /\ ((s0.`ca i).`nat \/ (s0.`ca i).`amt <= ((run s0 es).`ca i).`amt).
proof.
move=> hc ho; have [hk _] := keep_run es s0 s0 (keep_init s0) (fresh_init s0) hc.
by have := hk i ho; smt().
qed.

lemma new_holdings_clean (es : ev list) (s0 : st) (i : int) :
  cnt isexec s0 es = 0 => ((run s0 es).`ca i).`own => !(s0.`ca i).`own => ((run s0 es).`ca i).`clean.
proof.
move=> hc ho hn; have [_ hf] := keep_run es s0 s0 (keep_init s0) (fresh_init s0) hc.
by have := hf i ho; smt().
qed.

(* what a cleared call takes from controlled wrapped SOL is within its bound, so within what it is charged *)
lemma sumz_le (g h : int -> int) (l : int list) :
  (forall x, x \in l => g x <= h x) => sumz (map g l) <= sumz (map h l).
proof.
elim: l => [|x l ih] //= hl.
have h1 := hl x _; first by left.
have h2 := ih _; first by move=> y hy; apply hl; right.
by move: h1 h2; rewrite /sumz /=; smt().
qed.

lemma dr_le (s : st) (ids : int list) (bd : int -> int) (f : int -> acct) (i : int) :
  post s ids bd f => (forall j, 0 <= bd j) => i \in ids => dr s f i <= bd i.
proof.
move=> hp hb hi; rewrite /dr; have [p1 _] := hp i hi.
case: ((s.`ca i).`own /\ (s.`ca i).`nat) => h /=; last by smt().
by have [_ [_ [_ [_ [q5 _]]]]] := p1 _; smt().
qed.

op wsol (s0 s : st) = s.`wdrop - s0.`wdrop <= s.`out - s0.`out.

lemma out_mono_step (s : st) (e : ev) : !(acc s e /\ isexec e) => s.`out <= (step s e).`out.
proof.
move=> hx; rewrite /step; case: (acc s e) => ha //=.
case: e hx ha => [a|d|a ids bd f|c| |b|n] hx ha /=.
- by rewrite /inside /run_now /hold; case: (s.`locked) => /=; [case: (a = 0) | case: (spn s + a <= s.`cap)] => /=;
     case: (s.`held) => /=; smt().
- by rewrite /hold; case: (s.`held).
- have h0 : 0 <= a by move: ha; rewrite /callin_ok => /> /#.
  have := run_call_fields s a ids f; have := hold_fields s (HCall a ids f).
  by case: (eff_in_cases s a ids bd f) => [|[|]] /> /#.
- by rewrite /run_now /hold; case: (c <= s.`cap) => /=; case: (s.`held) => /=; smt().
- by move: hx; rewrite /isexec ha.
- by [].
- by [].
qed.

lemma wsol_step (s0 s : st) (e : ev) : wsol s0 s => !(acc s e /\ isexec e) => wsol s0 (step s e).
proof.
move=> hw hx; have ho := out_mono_step s e hx.
case: (step_ca s e hx) => [[_ hd] | [a ids bd f [ha [hp hs]]]].
- by move: hw; rewrite /wsol hd; smt().
- move: ha; rewrite /acc /callin_ok => /> h0 hb hsum.
  have hd : sumz (map (dr s f) ids) <= sumz (map bd ids).
  + by apply sumz_le => x hx'; apply (dr_le s ids bd f x hp hb hx').
  by move: hw; rewrite /wsol hs /run_call /with_ca /run_now /=; smt().
qed.

lemma wsol_charged (es : ev list) (s0 : st) :
  cnt isexec s0 es = 0 => (run s0 es).`wdrop - s0.`wdrop <= (run s0 es).`out - s0.`out.
proof.
have h : forall s, wsol s0 s => cnt isexec s es = 0 => wsol s0 (run s es).
- elim: es => [|e es ih] s hw; first by rewrite /run.
  rewrite run_cons /= => hc.
  have h1 : !(acc s e /\ isexec e) by smt(cnt_ge0).
  have h2 : cnt isexec (step s e) es = 0 by smt(cnt_ge0).
  exact: ih (step s e) (wsol_step s0 s e hw h1) h2.
by move=> hc; have := h s0 _ hc; rewrite /wsol.
qed.
