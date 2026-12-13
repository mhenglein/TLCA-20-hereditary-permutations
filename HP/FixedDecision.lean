import HP.LinkList
import HP.Replay

/-! Deciding a single type assignment on a normal term. The target may have
    intersections and arbitrary marker occurrences of either polarity. -/
namespace HP.Fixed
open Tm Ty Decision

def trial (w K : Nat) (t : Tm) (A : Ty) := (run (links w K) t []).test A

theorem valid_links (w K : Nat) : Valid (links w K) :=
  fun _ _ _ e => (links_short e).rel

theorem trial_sound (h : trial w K t A = true) : Has [] t A :=
  (run_sound (valid_links w K) t []).2 A h

/-- Try the smallest nontrivial width before constructing the full list.
    The small list can only certify success. -/
def test (t : Tm) (A : Ty) : Bool :=
  trial 1 2 t A || trial (width t A) (bound A + width t A) t A

theorem test_sound (h : test t A = true) : Has [] t A :=
  (Bool.or_eq_true_iff.mp h).elim trial_sound trial_sound

theorem test_iff (n : Normal t) : test t A = true ↔ Has [] t A := by
  refine ⟨test_sound,fun h => Bool.or_eq_true_iff.mpr (.inr ?_)⟩
  exact complete (valid_links _ _)
    (fun r => links_iff.mpr r) n h

def decideFixed (t : Tm) (A : Ty) (n : Normal t) : Decidable (Has [] t A) :=
  decidable_of_iff (test t A = true) (test_iff n)

end HP.Fixed
