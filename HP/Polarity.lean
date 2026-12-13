import HP.FiniteCoverage

/-! Variance of markers in the direction of a type demand. -/
namespace HP.Decision

/-- Starting at a goal (true), allow markers only after an odd number
    of arrow domains. Start at false for a variable declaration. -/
def Safe (b : Bool) : Ty → Prop
  | .top | .q _ => True
  | .p _ => b = false
  | .meet X Y => Safe b X ∧ Safe b Y
  | .arr X Y => Safe (!b) X ∧ Safe b Y

def safe (b : Bool) : Ty → Bool
  | .top | .q _ => true
  | .p _ => !b
  | .meet X Y => safe b X && safe b Y
  | .arr X Y => safe (!b) X && safe b Y

theorem safe_iff : safe b A = true ↔ Safe b A := by
  induction A generalizing b <;> cases b <;> simp_all [safe, Safe]

def MarkerFree : Ty → Prop
  | .top | .q _ => True
  | .p _ => False
  | .meet X Y | .arr X Y => MarkerFree X ∧ MarkerFree Y

theorem MarkerFree.safe (h : MarkerFree A) (b : Bool) : Safe b A := by
  induction A generalizing b <;> cases b <;> simp_all [MarkerFree, Safe]

end HP.Decision
