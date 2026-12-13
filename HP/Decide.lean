import HP.Checker

/-! A total coverage decision with finite counterexamples on its stated domain. -/
namespace HP.Decision
open Tm Family

/-- This root is known to be a permutation. Exposed markers all hold. -/
def root (u : Tm) : Ty → Bool
  | .top | .p _ => true
  | .q _ => false
  | .meet A B => root u A && root u B
  | .arr X Y => (analyse u [X]).test Y

def onSample : Tm → Ty → Bool
  | .lam u => root u
  | _ => fun _ => false

theorem sample_exact (g : Compact n 0 u) (s : Allows true A) :
    root u A = true ↔ Has [] (lam u) A := by
  induction A with
  | top => exact iff_of_true rfl .top
  | p d => exact iff_of_true rfl (characterization.mp g.finite.hereditary d)
  | q => exact iff_of_false (by simp [root]) has_lam_q
  | meet X Y ih jh =>
    rw [allow_meet] at s
    rw [root,Bool.and_eq_true,ih s.1,jh s.2]
    exact ⟨fun h => .intro h.1 h.2,fun h => ⟨.fst h,.snd h⟩⟩
  | arr X Y =>
    rw [allow_arr] at s
    have e : Context [X] := Context.cons (Γ := []) (by simp [Context]) s.1
    rw [root,compact_check g e (by simp) Y s.2]
    exact ⟨.lam,has_lam_arr⟩

theorem checker_ok : GoodCheck onSample := fun s g => sample_exact g s

/-- A witness and an unsupported input have different return values. -/
inductive Answer where
  | yes
  | no (counterexample : Tm)
  | unsupported
  deriving Repr, DecidableEq

def classify (A : Ty) : Answer :=
  if supported A then
    match findFailure onSample A with
    | none => .yes
    | some t => .no t
  else .unsupported

theorem yes_iff : classify A = .yes ↔
    supported A = true ∧ ∀ t, Closed t → Hereditary t → Has [] t A := by
  rw [← Coverage.common_iff]
  unfold classify
  split
  · rename_i ok
    rw [← find_none checker_ok ok]
    cases findFailure onSample A <;> simp [ok]
  · rename_i bad
    simp [bad]

theorem no_sound (h : classify A = .no t) :
    supported A = true ∧ Closed t ∧ FiniteHP t ∧ ¬ Has [] t A := by
  unfold classify at h
  split at h
  · rename_i ok
    split at h
    · cases h
    · rename_i b e
      cases h
      exact ⟨ok,find_some checker_ok ok e⟩
  · cases h

theorem unsupported_iff : classify A = .unsupported ↔ supported A = false := by
  unfold classify
  cases s : supported A <;> cases findFailure onSample A <;> simp

theorem markerFree_iff (s : MarkerFree A) : classify A = .yes ↔
    ∀ t, Closed t → Hereditary t → Has [] t A :=
  yes_iff.trans (and_iff_right (supported_of_allowed (s.safe true).allows))

/-- A constructive decision for the actual quantified proposition. -/
def decideCoverage (A : Ty) (s : supported A = true) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (classify A = .yes) (yes_iff.trans (and_iff_right s))

def decideMarkerFree (A : Ty) (s : MarkerFree A) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decideCoverage A (supported_of_allowed (s.safe true).allows)

/-- A family may be infinite. This only decides each coverage side condition. -/
theorem family_decision (S : Ty → Prop) (s : ∀ A, S A → supported A = true) :
    (∀ t, Closed t → (AcceptsAll S t ↔ Hereditary t)) ↔
      (∀ A, S A → classify A = .yes) ∧ Cofinal (Exposes S) := by
  rw [family_iff]
  apply and_congr_left
  intro _
  constructor
  · exact fun g A a => yes_iff.mpr ⟨s A a,fun t c h => g t c h A a⟩
  · exact fun g t c h A a => (yes_iff.mp (g A a)).2 t c h

end HP.Decision
