/-
FR-CCR: session keys, revocation and rotation, in Lean 4 (core only).
Ported from proofs/ec/Session.ec, which transcribes programs/frccr (13 December 2026).

  grant sc k x c  an executed SessionGrant (sc = 0, Ed25519) or SessionGrantFalcon (sc = 1) for key k:
                  the session becomes (sc, k, expires x, cap c, spent 0); the counter is kept.
  revoke, rotate  every session field back to zero except the counter.
  xferEd t l      a session transfer at slot t of l lamports: scheme 0, key not zero, t ≤ expiry, spent + l ≤ cap.
  xferFal t q l   the Falcon transfer, also needing q = counter; the counter then becomes q + 1.

Signatures are not modelled: the adversary holds every session key and schedules every event.
Lamports and slots are natural numbers, as u64 values are.
`out` and `granted` are ghost fields: lamports moved by session transfers, and the sum of granted caps.
-/
namespace Frccr.Session

structure St where
  scheme : Nat
  key : Nat
  expiry : Nat
  cap : Nat
  spent : Nat
  ctr : Nat
  out : Nat
  granted : Nat
deriving DecidableEq, Repr

inductive Ev where
  | grant (sc k x c : Nat)
  | revoke
  | rotate
  | xferEd (t l : Nat)
  | xferFal (t q l : Nat)
deriving DecidableEq, Repr

def ED : Nat := 0
def FAL : Nat := 1

def init : St := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def ended (s : St) : St := { s with scheme := 0, key := 0, expiry := 0, cap := 0, spent := 0 }

/-- What the program accepts. `cap` and `ctr` are switches for the broken twins: turning one off removes that check. -/
def accW (capCheck ctrCheck keyCheck : Bool) (s : St) : Ev → Bool
  | .grant sc _ _ _ => sc == ED || sc == FAL
  | .revoke => true
  | .rotate => true
  | .xferEd t l => s.scheme == ED && (!keyCheck || s.key != 0) && decide (t ≤ s.expiry)
                   && (!capCheck || decide (s.spent + l ≤ s.cap))
  | .xferFal t q l => s.scheme == FAL && (!keyCheck || s.key != 0) && decide (t ≤ s.expiry)
                      && (!ctrCheck || q == s.ctr) && (!capCheck || decide (s.spent + l ≤ s.cap))

def eff (s : St) : Ev → St
  | .grant sc k x c => { s with scheme := sc, key := k, expiry := x, cap := c, spent := 0, granted := s.granted + c }
  | .revoke => ended s
  | .rotate => ended s
  | .xferEd _ l => { s with spent := s.spent + l, out := s.out + l }
  | .xferFal _ q l => { s with spent := s.spent + l, ctr := q + 1, out := s.out + l }

def stepW (c q k : Bool) (s : St) (e : Ev) : St := if accW c q k s e then eff s e else s
def runW (c q k : Bool) (s : St) (es : List Ev) : St := es.foldl (stepW c q k) s

/-- The program as written: every check on. -/
abbrev acc := accW true true true
abbrev step := stepW true true true
abbrev run := runW true true true

/-! ## The outflow bound -/

def Inv (s : St) : Prop := s.spent ≤ s.cap ∧ s.out + (s.cap - s.spent) ≤ s.granted

theorem inv_init : Inv init := by simp [Inv, init]

theorem inv_step (s : St) (e : Ev) (h : Inv s) : Inv (step s e) := by
  unfold step stepW
  split
  · rename_i ha
    cases e <;> simp_all [Inv, eff, ended, accW] <;> omega
  · exact h

theorem inv_run (es : List Ev) (s : St) (h : Inv s) : Inv (run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step s e h)

/-- Over any schedule, session transfers move no more than the caps of the grants that executed. -/
theorem outflow_bound (es : List Ev) : (run init es).out ≤ (run init es).granted := by
  have := inv_run es init inv_init
  simp [Inv] at this
  omega

/-! ## Revocation and rotation -/

def isGrant : Ev → Bool
  | .grant .. => true
  | _ => false

theorem ended_stays (es : List Ev) (s : St) (h0 : s.key = 0) (hng : ∀ e ∈ es, isGrant e = false) :
    (run s es).key = 0 ∧ (run s es).out = s.out := by
  induction es generalizing s with
  | nil => exact ⟨h0, rfl⟩
  | cons e es ih =>
    have hg : isGrant e = false := hng e (by simp)
    have hrest : ∀ x ∈ es, isGrant x = false := fun x hx => hng x (by simp [hx])
    have hs : (step s e).key = 0 ∧ (step s e).out = s.out := by
      cases e <;> simp_all [step, stepW, accW, eff, ended, isGrant]
    obtain ⟨k, o⟩ := ih (step s e) hs.1 hrest
    exact ⟨k, o.trans hs.2⟩

/-- After a revoke or a rotation, nothing moves until the next grant. -/
theorem revoked_spends_nothing (es : List Ev) (s : St) (r : Ev) (hr : r = .revoke ∨ r = .rotate)
    (hng : ∀ e ∈ es, isGrant e = false) : (run (step s r) es).out = s.out := by
  have h : (step s r).key = 0 ∧ (step s r).out = s.out := by
    rcases hr with rfl | rfl <;> simp [step, stepW, accW, eff, ended]
  rw [(ended_stays es (step s r) h.1 hng).2, h.2]

/-! ## Expiry -/

theorem accepted_before_expiry (s : St) (t l q : Nat) :
    (acc s (.xferEd t l) = true → t ≤ s.expiry) ∧ (acc s (.xferFal t q l) = true → t ≤ s.expiry) := by
  constructor <;> intro h <;> simp_all [accW]

/-! ## Falcon counters never replay -/

theorem ctr_mono_step (s : St) (e : Ev) : s.ctr ≤ (step s e).ctr := by
  unfold step stepW
  split
  · rename_i ha; cases e <;> simp_all [eff, ended, accW] <;> omega
  · exact Nat.le_refl _

theorem ctr_mono (es : List Ev) (s : St) : s.ctr ≤ (run s es).ctr := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (ctr_mono_step s e) (ih _)

theorem falcon_no_replay (s : St) (t q l t' l' : Nat) (es : List Ev) (ha : acc s (.xferFal t q l) = true) :
    acc (run (step s (.xferFal t q l)) es) (.xferFal t' q l') = false := by
  have hs : (step s (.xferFal t q l)).ctr = q + 1 := by simp [step, stepW, ha, eff]
  have hm := ctr_mono es (step s (.xferFal t q l))
  rw [hs] at hm
  simp [accW]
  intros; omega

/-! ## Broken twins: each property fails once its check is removed -/

/-- Without the cap check, one grant of 5 lets 6 lamports out. -/
theorem twin_no_cap :
    let r := runW false true true init [.grant 0 7 100 5, .xferEd 1 6]
    ¬ r.out ≤ r.granted := by decide

/-- Without the counter check, one Falcon counter value is accepted twice. -/
theorem twin_no_ctr :
    let s := stepW true false true init (.grant 1 7 100 50)
    let s1 := stepW true false true s (.xferFal 1 0 1)
    accW true false true s (.xferFal 1 0 1) = true ∧ accW true false true s1 (.xferFal 2 0 1) = true := by decide

/-- A revoke that forgets to end the session: the revoked key spends again. -/
def stepNoReset (s : St) (e : Ev) : St := if e == .revoke then s else step s e

theorem twin_no_reset :
    let s := stepNoReset (step init (.grant 0 7 100 5)) .revoke
    (step s (.xferEd 1 3)).out ≠ s.out := by decide

end Frccr.Session
