import HP.MatchPlan

/-! The least width of a related pair is already visible at either
    endpoint. Count consecutive domains at each node, including nested
    domains. Do not add widths at unrelated nodes. -/
namespace HP.Matching
open Constraint Fixed

def fan : Ty → Nat
  | .arr X Y => max (arity Y + 1) (max (fan X) (fan Y))
  | .meet X Y => max (fan X) (fan Y)
  | _ => 0

private theorem count_chain (ts : List Ty) (k : Nat) :
    arity (arrows ts (.q k)) = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => rw [arrows_cons,arity,ih,List.length_cons]

theorem fan_chain (ts : List Ty) (k : Nat) :
    fan (arrows ts (.q k)) ≤ w ↔ ts.length ≤ w ∧ ∀ X ∈ ts, fan X ≤ w := by
  induction ts with
  | nil => simp [fan]
  | cons X ts ih =>
    simp only [arrows_cons,fan,count_chain,Nat.max_le,ih,List.length_cons,List.forall_mem_cons]
    exact ⟨fun ⟨a,b,_,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,Nat.le_of_succ_le a,c⟩⟩

theorem fan_bound (s : Shape w d X Y) : fan Y ≤ w := by
  induction d generalizing X Y with
  | zero => cases s; exact Nat.zero_le _
  | succ d ih =>
    cases s with
    | @next xs _ _ _ links _ _ len =>
      apply (fan_chain _ _).mpr
      refine ⟨by simpa using len,?_⟩
      intro A m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact ih (links x h).symm

theorem fit_fan (r : Rel d X Y) (h : fan X ≤ w ∨ fan Y ≤ w) : Shape w d X Y := by
  induction d generalizing X Y with
  | zero => cases r; exact .zero
  | succ d ih =>
    cases r with
    | @next xs ys _ k rel sep perm =>
      rcases h with e|e
      · obtain ⟨l,a⟩ := (fan_chain _ _).mp e
        apply Shape.next _ sep perm (by simpa [perm.length_eq] using l)
        intro x m
        exact ih (rel x m) (.inr (a _ (List.mem_map.mpr ⟨x,perm.mem_iff.mpr m,rfl⟩)))
      · obtain ⟨l,a⟩ := (fan_chain _ _).mp e
        apply Shape.next _ sep perm (by simpa using l)
        intro x m
        exact ih (rel x m) (.inl (a _ (List.mem_map.mpr ⟨x,m,rfl⟩)))

theorem shape_iff : Shape w d X Y ↔ Rel d X Y ∧ fan Y ≤ w :=
  ⟨fun h => ⟨h.rel,fan_bound h⟩,fun h => fit_fan h.1 (.inr h.2)⟩

theorem fan_eq (r : Rel d X Y) : fan X = fan Y := by
  exact Nat.le_antisymm (fan_bound (fit_fan r (.inr (Nat.le_refl _))).symm)
    (fan_bound (fit_fan r (.inl (Nat.le_refl _))))

end HP.Matching
