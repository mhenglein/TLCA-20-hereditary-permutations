import HP.Reduction
import HP.Combined

/-! A public interface that keeps unresolved questions explicit. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

def assess (A : Ty) : Option Bool :=
  if ready fits A then some (reduce checkGoals A) else none

theorem assess_ok : assess A = some b →
    (b = true ↔ ∀ t, Closed t → Hereditary t → Has [] t A) := by
  unfold assess
  split
  · rename_i s
    intro e
    cases e
    exact decide_iff s
  · intro h; cases h

theorem assess_none : assess A = none ↔ ready fits A = false := by
  simp [assess]

def combined (n : Nat) (A : Ty) : Option Bool :=
  match resolve n A with
  | .no _ => some false
  | .yes => some true
  | .unsupported => assess A

theorem combined_ok (h : combined n A = some b) :
    b = true ↔ ∀ t, Closed t → Hereditary t → Has [] t A := by
  unfold combined at h
  cases e : resolve n A with
  | yes =>
    rw [e] at h
    cases h
    exact iff_of_true rfl (resolve_yes e)
  | no t =>
    rw [e] at h
    cases h
    obtain ⟨c,f,g⟩ := resolve_no e
    exact iff_of_false (by decide) fun all => g (all t c f.hereditary)
  | unsupported => rw [e] at h; exact assess_ok h

def covered (A : Ty) := available A || ready fits A

theorem combined_total (s : covered A = true) (n : Nat) : combined n A ≠ none := by
  unfold combined
  cases e : resolve n A with
  | yes | no => intro h; cases h
  | unsupported =>
    intro h
    have u := (Bool.or_eq_true_iff.mp s).resolve_left fun f => no_miss f _ e
    exact Bool.noConfusion (u.symm.trans (assess_none.mp h))

theorem combined_iff (s : covered A = true) :
    combined n A = some true ↔ ∀ t, Closed t → Hereditary t → Has [] t A := by
  constructor
  · exact fun h => (combined_ok h).mp rfl
  · intro h
    cases e : combined n A with
    | none => exact (combined_total s n e).elim
    | some b => rw [(combined_ok e).mpr h]

def decideCovered (A : Ty) (s : covered A = true) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (combined 0 A = some true) (combined_iff s)

theorem finds_failure (h : ∃ t, Closed t ∧ Hereditary t ∧ ¬ Has [] t A) :
    ∃ n, combined n A = some false := by
  obtain ⟨n,t,e⟩ := resolve_failure.mp h
  exact ⟨n,by rw [combined,e]⟩

end HP.Joint
