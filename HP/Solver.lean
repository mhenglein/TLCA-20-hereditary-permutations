import HP.Symbolic
import HP.Universal

/-! Reuse the two coverage traversals. The equality of the direct
    results includes the identity of the first failing tree. -/
namespace HP.Constraint
open Tm Decision Fixed Joint

theorem same (n : Normal t) : test t A = Fixed.test t A :=
  Bool.eq_iff_iff.mpr ((test_iff n).trans (Fixed.test_iff n).symm)

private theorem find_same {xs : List α} {f g : α → Option Tm}
    (e : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons,e x List.mem_cons_self,ih fun y h =>
      e y (List.mem_cons_of_mem _ h)]

private theorem product_same {gen : Nat → Visit Tm} {R : Nat → Tm → Prop}
    (h : ∀ i f g, (∀ u, R i u → f u = g u) → gen i f = gen i g)
    (js : List Nat) {f g : List Tm → Option Tm}
    (e : ∀ us, PairwiseRel R js us → f us = g us) :
    product gen js f = product gen js g := by
  induction js generalizing f g with
  | nil => exact e [] .nil
  | cons i js ih =>
    rw [product,product]
    apply h
    intro u a
    exact ih fun _ b => e _ (.cons a b)

theorem scan_same (n e i : Nat) (f g : Tm → Option Tm)
    (u : ∀ t, Deep.Basis n e i t → f t = g t) :
    Deep.scan n e i f = Deep.scan n e i g := by
  induction n generalizing e i f g with
  | zero => exact u _ rfl
  | succ n ih =>
    rw [Deep.scan,Deep.scan,u _ (.inl rfl)]
    congr 1
    funext _
    apply find_same
    intro m l
    apply find_same
    intro js p
    apply product_same (ih 1)
    intro us h
    exact u _ (.inr ⟨m,js,us,List.mem_range.mp l,
      (orders_iff List.length_range).mp p,h,rfl⟩)

def checkList (xs : List Request) (t : Tm) : Bool :=
  if t = cap 0 (budget xs) then Deep.capAnswers xs
  else xs.any fun a => test (lam t) (.arr a.1 a.2)

theorem list_same (n : Normal t) : checkList xs t = Deep.checkList xs t := by
  unfold checkList Deep.checkList Joint.succeeds
  have e : (fun a : Request => test (lam t) (.arr a.1 a.2)) =
      (fun a => Fixed.test (lam t) (.arr a.1 a.2)) :=
    funext fun _ => same (t := lam t) n
  rw [e]

def miss (xs : List Request) : Option Tm :=
  Deep.scan (budget xs) 0 0 fun t => if checkList xs t then none else some t

theorem miss_same (xs : List Request) : miss xs = Deep.miss xs := by
  unfold miss Deep.miss
  apply scan_same
  intro t u
  rw [list_same u.bound.normal]

theorem miss_some (h : miss xs = some t) :
    TreeAt (budget xs) (budget xs) 0 t ∧ ∀ a ∈ xs, ¬ accepts t a :=
  Deep.miss_some ((miss_same xs).symm.trans h)

def covers (xs : List Request) := (miss xs).isNone

theorem covers_iff : covers xs = true ↔ Covers xs := by
  rw [covers,miss_same]; exact Deep.covers_iff

def viaChildren (A : Ty) := reduce (fun D ys => covers (goals D ys)) A

theorem viaChildren_iff : viaChildren A = true ↔
    ∀ t, Closed t → Hereditary t → Has [] t A :=
  unrestricted _ (fun _ _ => covers_iff)

def checkRoot (A : Ty) (t : Tm) : Bool :=
  if t = cap 0 (span A) then Deep.capTest A else test (lam t) A

def counterexample (A : Ty) : Option Tm :=
  Deep.scan (span A) 0 0 fun t => if checkRoot A t then none else some (lam t)

theorem counterexample_same (A : Ty) : counterexample A = Deep.counterexample A := by
  unfold counterexample Deep.counterexample
  apply scan_same
  intro t u
  unfold checkRoot Deep.checkRoot
  rw [same (t := lam t) u.bound.normal]

theorem counterexample_iff : counterexample A = none ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := by
  rw [counterexample_same,Deep.counterexample_iff]

theorem counterexample_some (h : counterexample A = some t) :
    Counter A t ∧ Normal t ∧ ∃ u, t = lam u ∧ TreeAt (span A) (span A) 0 u :=
  Deep.counterexample_some ((counterexample_same A).symm.trans h)

def decideCoverage (A : Ty) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (viaChildren A = true) viaChildren_iff

end HP.Constraint
