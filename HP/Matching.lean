import HP.MatchSearch
import HP.Fan
import HP.Connect

/-! Matching refines the constraint solver at every budget. The two
    coverage procedures keep their traversal and failure order. -/
namespace HP.Matching
open Tm Decision Fixed Joint Constraint

/-- Decide the original relation with no supplied width. -/
def related (d : Nat) (X Y : Ty) := linked (fan Y) d X Y

theorem related_iff : related d X Y = true ↔ Rel d X Y := by
  rw [related,linked_iff,shape_iff]
  exact ⟨And.left,fun h => ⟨h,Nat.le_refl _⟩⟩

def decideRelation (d : Nat) (X Y : Ty) : Decidable (Rel d X Y) :=
  decidable_of_iff (related d X Y = true) related_iff

/-- Only names below the rigid bound may be compared literally. -/
def checkPair (b w : Nat) : Engine := fun d X Y =>
  if bound X ≤ b ∧ bound Y ≤ b then guardCheck (linked w d X Y)
  else fun k => Edge.connectWith b w d X Y (viable b k)

theorem accurate : Accurate b w (checkPair b w) := by
  intro n d X Y a c
  unfold checkPair
  split
  · rename_i e
    apply (under_of (guard_ok _)).change
    intro ρ f
    have x : val ρ X = X := (agree_val (σ := id) f ((fitsBound X).up e.1)).trans (val_id X)
    have y : val ρ Y = Y := (agree_val (σ := id) f ((fitsBound Y).up e.2)).trans (val_id Y)
    rw [x,y,linked_iff]
  · apply ((connect_under a c).both viable_ok (fun _ _ _ => Iff.rfl)).change
    exact fun _ _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩

def trial (w : Nat) (t : Tm) (A : Ty) : Bool :=
  attempt (checkPair (bound A) w) w t A

theorem trial_iff : trial w t A = true ↔ (meaning w t []).test A :=
  attempt_iff accurate

theorem trial_same (w : Nat) (t : Tm) (A : Ty) :
    trial w t A = Constraint.trial w t A :=
  Bool.eq_iff_iff.mpr (trial_iff.trans Constraint.trial_iff.symm)

def test (t : Tm) (A : Ty) : Bool :=
  trial 1 t A || trial (width t A) t A

theorem test_same (t : Tm) (A : Ty) : test t A = Constraint.test t A := by
  rw [test,Constraint.test,trial_same,trial_same]

theorem sound (h : test t A = true) : Has [] t A :=
  Constraint.sound ((test_same t A).symm.trans h)

theorem complete (n : Normal t) (h : Has [] t A) : test t A = true :=
  (test_same t A).trans (Constraint.complete n h)

theorem test_iff (n : Normal t) : test t A = true ↔ Has [] t A :=
  ⟨sound,complete n⟩

def decideFixed (t : Tm) (A : Ty) (n : Normal t) : Decidable (Has [] t A) :=
  decidable_of_iff (test t A = true) (test_iff n)

def checkList (xs : List Request) (t : Tm) : Bool :=
  if t = cap 0 (budget xs) then Deep.capAnswers xs
  else xs.any fun a => test (lam t) (.arr a.1 a.2)

theorem list_same (xs : List Request) (t : Tm) :
    checkList xs t = Constraint.checkList xs t := by
  simp only [checkList,Constraint.checkList,test_same]

def miss (xs : List Request) : Option Tm :=
  Deep.scan (budget xs) 0 0 fun t => if checkList xs t then none else some t

theorem miss_same (xs : List Request) : miss xs = Constraint.miss xs := by
  simp only [miss,Constraint.miss,list_same]

theorem miss_some (h : miss xs = some t) :
    TreeAt (budget xs) (budget xs) 0 t ∧ ∀ a ∈ xs, ¬ accepts t a :=
  Constraint.miss_some ((miss_same xs).symm.trans h)

def covers (xs : List Request) := (miss xs).isNone

theorem covers_iff : covers xs = true ↔ Covers xs := by
  rw [covers,miss_same]; exact Constraint.covers_iff

def viaChildren (A : Ty) := reduce (fun D ys => covers (goals D ys)) A

theorem viaChildren_iff : viaChildren A = true ↔
    ∀ t, Closed t → Hereditary t → Has [] t A :=
  unrestricted _ (fun _ _ => covers_iff)

def checkRoot (A : Ty) (t : Tm) : Bool :=
  if t = cap 0 (span A) then Deep.capTest A else test (lam t) A

def counterexample (A : Ty) : Option Tm :=
  Deep.scan (span A) 0 0 fun t => if checkRoot A t then none else some (lam t)

theorem counterexample_same (A : Ty) : counterexample A = Constraint.counterexample A := by
  have h (t : Tm) : checkRoot A t = Constraint.checkRoot A t := by
    rw [checkRoot,Constraint.checkRoot,test_same]
  simp only [counterexample,Constraint.counterexample,h]

theorem counterexample_iff : counterexample A = none ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := by
  rw [counterexample_same,Constraint.counterexample_iff]

theorem counterexample_some (h : counterexample A = some t) :
    Counter A t ∧ Normal t ∧ ∃ u, t = lam u ∧ TreeAt (span A) (span A) 0 u :=
  Constraint.counterexample_some ((counterexample_same A).symm.trans h)

def decideCoverage (A : Ty) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (viaChildren A = true) viaChildren_iff

end HP.Matching
