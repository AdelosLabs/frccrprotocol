/-
FR-CCR: the mode machine (main, recovery, frozen) and the recovery claim, in Lean 4 (core only).
Ported from proofs/ec/Recovery.ec and proofs/ec/Claim.ec, which transcribe programs/frccr (14 December 2026).

  exec t k   an executed reveal on track t (0 main, 1 recovery) of a rotation or another action: needs the account
             not frozen, t the current track, and only rotations on the recovery track. A rotation resets both
             counters, starts a new epoch, returns to main and clears any claim. A main-track action cancels a claim.
  die        the current attempt dies: that track's counter goes up; at A, main moves to recovery (clearing any
             claim) and recovery moves to frozen.
  claim      the recovery key opens a claim: needs main, no claim pending, and two recovery attempts after this one
             (rj + 2 < A, machine::bare_spare). It burns one recovery attempt and records the slot (at least 1).
  finish     anyone ends a claim whose wait is over (claim + D ≤ now): the account moves to recovery.
  bare l     the owner's wallet sends a bare recovery reveal (a recovery-key veto, or a claim the adversary withholds)
             while the account is in main mode, in ANY main state: a claim may be pending and no attempt may be spare.
             Sending publishes the current recovery credential whether or not the program accepts it. The program
             retires the attempt only if the reveal lands (l), no claim is pending and two attempts are spare.
             (A wallet whose finalized view lags only sends for an attempt that was current in main mode, which is the
             same event taken earlier. A wallet told a counter AHEAD of the true one would reveal a future attempt; the
             model excludes it by the provider assumption of Rule D, which the wallets enforce by agreement.)
  tick n     the clock moves forward by n > 0.
  Both ways into recovery mode, the main track running out and a finished claim, skip the recovery attempt that was
  current (machine::enter_recovery).
`gen` counts claims ever opened and `fin` records that a claim finished; `exp` is one past the highest recovery
attempt whose credential a bare reveal has published this epoch. All three are ghost fields.
The adversary schedules every event, the recovery key's claims included.
-/
namespace Frccr.Claim

def MAIN : Nat := 0
def RECOVERY : Nat := 1
def FROZEN : Nat := 2

inductive Kind where | rot | other
deriving DecidableEq, Repr

inductive Ev where
  | exec (t : Nat) (k : Kind)
  | die
  | claim
  | bare (lands : Bool)
  | finish
  | tick (n : Nat)
deriving DecidableEq, Repr

structure St where
  mode : Nat
  epoch : Nat
  mj : Nat
  rj : Nat
  now : Nat
  claim : Nat
  gen : Nat
  fin : Bool
  exp : Nat
deriving DecidableEq, Repr

def init : St := ⟨0, 0, 0, 0, 0, 0, 0, false, 0⟩

def cur (s : St) : Nat := if s.mode = RECOVERY then 1 else 0

/-- Switches for the broken twins: `cancel` (a main-track action cancels a claim), `wait` (finish waits D slots),
`spare` (a claim keeps recovery attempts back at all), `two` (accepted bare reveals keep two attempts back, not one),
`skip` (main-track exhaustion skips the recovery attempt that was current), `fskip` (so does a finished claim). -/
structure Rules where
  cancel : Bool := true
  wait : Bool := true
  spare : Bool := true
  two : Bool := true
  skip : Bool := true
  fskip : Bool := true

section
variable (A D : Nat) (R : Rules)

def acc (s : St) : Ev → Bool
  | .exec t k => s.mode != FROZEN && t == cur s && (t != 1 || k == .rot)
  | .die => s.mode != FROZEN
  | .claim => s.mode == MAIN && s.claim == 0 && (!R.spare || decide (s.rj + (if R.two then 2 else 1) < A))
  | .bare _ => s.mode == MAIN
  | .finish => s.mode == MAIN && s.claim != 0 && (!R.wait || decide (s.claim + D ≤ s.now))
  | .tick n => decide (0 < n)

def eff (s : St) : Ev → St
  | .exec t k =>
    if k = .rot then { s with mode := MAIN, epoch := s.epoch + 1, mj := 0, rj := 0, claim := 0, fin := false, exp := 0 }
    else { s with claim := if R.cancel && t == 0 then 0 else s.claim }
  | .die =>
    if cur s = 0 then
      { s with mode := if A ≤ s.mj + 1 then RECOVERY else s.mode, mj := s.mj + 1,
               claim := if A ≤ s.mj + 1 then 0 else s.claim,
               rj := if A ≤ s.mj + 1 ∧ R.skip = true ∧ s.rj + 1 < A then s.rj + 1 else s.rj }
    else { s with mode := if A ≤ s.rj + 1 then FROZEN else s.mode, rj := s.rj + 1 }
  | .claim => { s with rj := s.rj + 1, claim := if 1 ≤ s.now then s.now else 1, gen := s.gen + 1, exp := max s.exp (s.rj + 1) }
  | .bare l => { s with rj := if l = true ∧ s.claim = 0 ∧ s.rj + (if R.two then 2 else 1) < A then s.rj + 1 else s.rj,
                        exp := max s.exp (s.rj + 1) }
  | .finish => { s with mode := RECOVERY, claim := 0, fin := true,
                        rj := if R.fskip = true ∧ s.rj + 1 < A then s.rj + 1 else s.rj }
  | .tick n => { s with now := s.now + n }

def stepR (s : St) (e : Ev) : St := if acc A D R s e then eff A R s e else s
def runR (s : St) (es : List Ev) : St := es.foldl (stepR A D R) s

/-- Executed main-track actions along a schedule (a ghost count). -/
def mexecs : St → List Ev → Nat
  | _, [] => 0
  | s, e :: es => (match e with
      | .exec t k => if acc A D R s (.exec t k) && t == 0 then 1 else 0
      | _ => 0) + mexecs (stepR A D R s e) es
end

/-- The program as written. -/
abbrev step (A D : Nat) := stepR A D {}
abbrev run (A D : Nat) := runR A D {}

section
variable (A D : Nat)

theorem recovery_only_rotates (s : St) (k : Kind) (h : acc A D {} s (.exec 1 k) = true) : k = .rot := by
  cases k <;> simp_all [acc]

theorem owner_cancels (s : St) (k : Kind) (h : acc A D {} s (.exec 0 k) = true) :
    (step A D s (.exec 0 k)).claim = 0 := by
  cases k <;> simp [step, stepR, h, eff]

theorem finish_waits (s : St) (h : acc A D {} s .finish = true) : s.claim ≠ 0 ∧ s.claim + D ≤ s.now := by
  simp_all [acc]

theorem step_mono (s : St) (e : Ev) : s.now ≤ (step A D s e).now ∧ s.gen ≤ (step A D s e).gen := by
  unfold step stepR
  split
  · cases e with
    | exec t k => cases k <;> simp [eff]
    | die => simp only [eff]; split <;> simp
    | claim => simp [eff]
    | bare l => simp [eff]
    | finish => simp [eff]
    | tick n => simp [eff]
  · simp

theorem run_mono (es : List Ev) (s : St) : s.now ≤ (run A D s es).now ∧ s.gen ≤ (run A D s es).gen := by
  induction es generalizing s with
  | nil => simp [run, runR]
  | cons e es ih =>
    have h1 := step_mono A D s e
    have h2 := ih (step A D s e)
    exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

/-- A step that opens no claim never sets one. -/
theorem step_keeps (s : St) (e : Ev) (hg : (step A D s e).gen = s.gen) :
    (step A D s e).claim = 0 ∨ (step A D s e).claim = s.claim := by
  unfold step stepR at hg ⊢
  by_cases ha : acc A D {} s e = true
  · rw [if_pos ha] at hg ⊢
    cases e with
    | exec t k => cases k <;> by_cases ht : t = 0 <;> simp [eff, ht]
    | die => simp only [eff]; split <;> (try split) <;> simp
    | claim => simp [eff] at hg
    | bare l => simp [eff]
    | finish => simp [eff]
    | tick n => simp [eff]
  · rw [if_neg ha]; simp

theorem run_keeps (es : List Ev) (s : St) (hg : (run A D s es).gen = s.gen) :
    (run A D s es).claim = 0 ∨ (run A D s es).claim = s.claim := by
  induction es generalizing s with
  | nil => simp [run, runR]
  | cons e es ih =>
    have h1 := step_mono A D s e
    have h2 := run_mono A D es (step A D s e)
    have hr : run A D s (e :: es) = run A D (step A D s e) es := rfl
    rw [hr] at hg ⊢
    have hs : (step A D s e).gen = s.gen := by omega
    have := step_keeps A D s e hs
    rcases ih (step A D s e) (by omega) with h | h
    · exact Or.inl h
    · rw [h]; exact this

theorem run_stays_clear (es : List Ev) (s : St) (h0 : s.claim = 0) (hg : (run A D s es).gen = s.gen) :
    (run A D s es).claim = 0 := by
  rcases run_keeps A D es s hg with h | h <;> simp_all

/-- With no new claim opened, one executed main-track action leaves no claim pending at the end. -/
theorem silence_or_cancel (es : List Ev) (s : St) (hg : (run A D s es).gen = s.gen)
    (hm : 0 < mexecs A D {} s es) : (run A D s es).claim = 0 := by
  induction es generalizing s with
  | nil => simp [mexecs] at hm
  | cons e es ih =>
    have h1 := step_mono A D s e
    have h2 := run_mono A D es (step A D s e)
    have hr : run A D s (e :: es) = run A D (step A D s e) es := rfl
    rw [hr] at hg ⊢
    have hrg : (run A D (step A D s e) es).gen = (step A D s e).gen := by omega
    by_cases hrest : 0 < mexecs A D {} (step A D s e) es
    · exact ih (step A D s e) hrg hrest
    · -- this step was the executed main-track action
      apply run_stays_clear A D es (step A D s e) _ hrg
      have hrest' : ¬ 0 < mexecs A D {} (stepR A D {} s e) es := hrest
      clear hrest
      cases e with
      | exec t k =>
        simp only [mexecs] at hm
        by_cases hx : (acc A D {} s (.exec t k) && t == 0) = true
        · simp at hx
          obtain ⟨ha, rfl⟩ := hx
          exact owner_cancels A D s k ha
        · rw [if_neg hx] at hm; omega
      | die => simp only [mexecs] at hm; omega
      | claim => simp only [mexecs] at hm; omega
      | bare l => simp only [mexecs] at hm; omega
      | finish => simp only [mexecs] at hm; omega
      | tick n => simp only [mexecs] at hm; omega

/-- A recovery that finishes on the claim pending in `s` had no main-track action since and waited D slots. -/
theorem finish_needs_silence (es : List Ev) (s : St) (_hc : s.claim ≠ 0) (hg : (run A D s es).gen = s.gen)
    (hf : acc A D {} (run A D s es) .finish = true) :
    mexecs A D {} s es = 0 ∧ s.claim + D ≤ (run A D s es).now := by
  have ⟨hfc, hfd⟩ := finish_waits A D _ hf
  have hk : (run A D s es).claim = s.claim := by
    rcases run_keeps A D es s hg with h | h
    · exact absurd h hfc
    · exact h
  refine ⟨?_, by omega⟩
  by_cases hm : 0 < mexecs A D {} s es
  · exact absurd (silence_or_cancel A D es s hg hm) hfc
  · omega

/-- Each claim burns one recovery attempt and never the last: claims alone cannot freeze an account. -/
theorem claims_cost_attempts (s : St) (h : acc A D {} s .claim = true) :
    (step A D s .claim).rj = s.rj + 1 ∧ (step A D s .claim).rj < A ∧ (step A D s .claim).mode = s.mode := by
  simp [acc] at h
  simp [step, stepR, acc, eff, h]
  omega

theorem frozen_executes_nothing (s : St) (t : Nat) (k : Kind) (h : s.mode = FROZEN) :
    acc A D {} s (.exec t k) = false := by
  simp [acc, h]

theorem frozen_stays (es : List Ev) (s : St) (h : s.mode = FROZEN) : (run A D s es).mode = FROZEN := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    unfold stepR
    split
    · rename_i ha; cases e <;> simp_all [acc, eff, FROZEN, MAIN]
    · exact h

/-! The mode invariant: why the account is where it is. -/

def Inv (A : Nat) (s : St) : Prop :=
  (s.mode = MAIN ∨ s.mode = RECOVERY ∨ s.mode = FROZEN)
  ∧ (s.claim ≠ 0 → s.mode = MAIN)
  ∧ (s.mode = RECOVERY → A ≤ s.mj ∨ s.fin = true)
  ∧ (s.mode = FROZEN → A ≤ s.rj)
  ∧ (s.mode = MAIN → s.rj + 1 < A)
  ∧ s.exp ≤ s.rj + 1
  ∧ (s.mode = RECOVERY → s.exp ≤ s.rj)

theorem inv_init (hA : 1 < A) : Inv A init := by simp [Inv, init, MAIN, RECOVERY, FROZEN]; omega

theorem inv_step (hA : 1 < A) (s : St) (e : Ev) (h : Inv A s) : Inv A (step A D s e) := by
  unfold step stepR
  split
  · rename_i ha
    simp only [Inv, MAIN, RECOVERY, FROZEN] at h ⊢
    cases e with
    | exec t k =>
      cases k <;> simp_all [eff, acc, cur, MAIN, RECOVERY, FROZEN] <;> (try omega) <;>
        by_cases ht : t = 0 <;> simp_all <;> omega
    | die =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp only [acc, FROZEN, bne_iff_ne, ne_eq] at ha
      unfold eff cur
      repeat' split
      all_goals simp only [MAIN, RECOVERY, FROZEN] at *
      all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | omega | contradiction | (simp only [true_and, and_true, not_and] at *; omega) | (intro hh; omega) | simp | (simp at *) | (intro hh; simp_all)
    | claim => simp_all [eff, acc, MAIN] <;> omega
    | bare l =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp only [acc, FROZEN, MAIN, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_true, Bool.false_or] at ha
      unfold eff
      repeat' split
      all_goals simp only [MAIN, RECOVERY, FROZEN] at *
      all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | omega | contradiction | (simp only [true_and, not_and] at *; omega) | (intro hh; omega) | simp | (simp at *) | (intro hh; simp_all) | (simp_all; omega)
    | finish =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp only [acc, FROZEN, MAIN, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_true, Bool.false_or] at ha
      unfold eff
      repeat' split
      all_goals simp only [MAIN, RECOVERY, FROZEN] at *
      all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | omega | contradiction | (simp only [true_and, not_and] at *; omega) | (intro hh; omega) | simp | (simp at *) | (intro hh; simp_all) | (simp_all; omega)
    | tick n => simp_all [eff]
  · exact h

theorem inv_run (hA : 1 < A) (es : List Ev) (s : St) (h : Inv A s) : Inv A (run A D s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step A D hA s e h)

/-- In recovery, either the main track ran out (A deaths this epoch) or a claim finished. -/
theorem recovery_reasons (hA : 1 < A) (es : List Ev) (h : (run A D init es).mode = RECOVERY) :
    A ≤ (run A D init es).mj ∨ (run A D init es).fin = true :=
  (inv_run A D hA es init (inv_init A hA)).2.2.1 h

/-- Recovery mode never stands on a recovery attempt whose credential a bare reveal has published: sent by the owner
in any main state, landed, withheld or refused. The rotation it commits to uses a secret nobody else has seen. -/
theorem recovery_unexposed (hA : 1 < A) (es : List Ev) (h : (run A D init es).mode = RECOVERY) :
    (run A D init es).exp ≤ (run A D init es).rj :=
  (inv_run A D hA es init (inv_init A hA)).2.2.2.2.2.2 h

/-- A track executes only in its own mode. -/
theorem current_track_only (s : St) (t : Nat) (k : Kind) (hi : Inv A s) (h : acc A D {} s (.exec t k) = true) :
    (t = 0 → s.mode = MAIN) ∧ (t = 1 → s.mode = RECOVERY) := by
  simp only [Inv, MAIN, RECOVERY, FROZEN] at hi
  simp [acc, cur, FROZEN, MAIN, RECOVERY] at h ⊢
  constructor <;> intro ht <;> subst ht <;> by_cases hm : s.mode = 1 <;> simp [hm] at h <;> omega

end

/-! ## Broken twins, with A = 3 attempts and a wait of D = 10 slots -/

/-- Without the cancel, the owner acts during the wait and the claim still finishes. -/
theorem twin_no_cancel :
    let R : Rules := { cancel := false }
    let s := runR 3 10 R init [.tick 1, .claim, .exec 0 .other, .tick 10]
    acc 3 10 R s .finish = true ∧ mexecs 3 10 R init [.tick 1, .claim, .exec 0 .other, .tick 10] = 1 := by decide

/-- Without the wait, a claim finishes in the slot it opened. -/
theorem twin_no_wait :
    let R : Rules := { wait := false }
    let s := runR 3 10 R init [.tick 1, .claim]
    acc 3 10 R s .finish = true ∧ ¬ (s.claim + 10 ≤ s.now) := by decide

/-- Without the spare rule, three claims the owner cancels burn every recovery attempt; with it, the second is refused. -/
theorem twin_no_spare :
    let es := [Ev.tick 1, .claim, .exec 0 .other, .claim, .exec 0 .other, .claim]
    (runR 3 10 { spare := false } init es).rj = 3 ∧ (run 3 10 init es).rj = 1 := by decide

/-- Keeping one attempt back instead of two: a second claim reaches the last recovery attempt, a veto sent while it
is pending publishes that attempt, and the finished claim has nothing to skip to. -/
theorem twin_one_spare :
    let es := [Ev.tick 1, .claim, .exec 0 .other, .claim, .bare false, .tick 10, .finish]
    let t := runR 3 10 { two := false } init es
    t.mode = RECOVERY ∧ t.rj < t.exp ∧ (run 3 10 init es).mode = MAIN := by decide

/-- The reviewer's lost-phone flow: the owner opens a claim, then presses veto while it is pending. The program
refuses the veto, but the wallet sent it. Without the skip in `finish`, recovery mode starts on that attempt; with
it, the attempt after. -/
theorem twin_no_finish_skip :
    let es := [Ev.tick 1, .claim, .bare true, .tick 10, .finish]
    let t := runR 4 10 { fskip := false } init es
    let u := run 4 10 init es
    t.mode = RECOVERY ∧ t.rj < t.exp ∧ u.mode = RECOVERY ∧ u.exp ≤ u.rj := by decide

/-- Without the skip, a withheld recovery veto and a burned main track leave recovery mode on the exposed attempt;
with it, the attempt after it is current. -/
theorem twin_no_skip :
    let es := [Ev.bare false, .die, .die, .die]
    let t := runR 3 10 { skip := false } init es
    t.mode = RECOVERY ∧ t.rj < t.exp ∧ (run 3 10 init es).mode = RECOVERY ∧ (run 3 10 init es).exp ≤ (run 3 10 init es).rj := by decide

end Frccr.Claim
