import HP.MarkerTransfer
import HP.Quick

/-! Compact concrete marker names without changing the order of the
counterexample search. Both maps meet the span cutoff on their inputs. -/
namespace HP.Marker
open Decision Fixed Deep Tm

def indices : Ty → List Nat
  | .top | .q _ => []
  | .p j => [j]
  | .arr X Y | .meet X Y => indices X ++ indices Y

theorem indices_rename (f : Nat → Nat) (A : Ty) :
    indices (rename f A) = (indices A).map f := by
  induction A <;> simp_all [indices,rename]

theorem undo (e : ∀ j ∈ indices A, g (f j) = j) : rename g (rename f A) = A := by
  induction A with
  | top | q => rfl
  | p j => exact congrArg Ty.p (e _ List.mem_cons_self)
  | meet X Y x y | arr X Y x y =>
    rw [rename,rename,x (fun _ i => e _ (List.mem_append_left _ i)),
      y (fun _ i => e _ (List.mem_append_right _ i))]

def compact (A : Ty) := rename (name (span A) (indices A)) A

theorem compact_bound (h : j ∈ indices (compact A)) : j < span A + (indices A).length := by
  rw [compact,indices_rename] at h
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  exact name_small m

theorem name_above (s : Nat) (ns : List Nat) : Above s (name s ns) := by
  intro j
  unfold name
  split
  · exact .inl rfl
  · rename_i h
    refine .inr ⟨Nat.le_of_not_gt h,?_⟩
    split
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

def restore (s : Nat) (ns : List Nat) (j : Nat) : Nat :=
  if j < s then j else max s (ns[j-s]?.getD j)

theorem restore_above (s : Nat) (ns : List Nat) : Above s (restore s ns) := by
  intro j
  unfold restore
  split
  · exact .inl rfl
  · exact .inr ⟨by omega,Nat.le_max_left ..⟩

theorem restore_name (s : Nat) (h : j ∈ ns) : restore s ns (name s ns j) = j := by
  by_cases b : j < s
  · rw [name,if_pos b,restore,if_pos b]
  have ix := @List.idxOf_lt_length_of_mem Nat j _ instEquivBEqOfLawfulBEq ns h
  rw [name,if_neg b,if_pos h,restore,if_neg (by omega),Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem ix,List.getElem_idxOf]
  exact Nat.max_eq_right (Nat.le_of_not_gt b)

theorem compact_iff (a : TreeAt w (span A) 0 t) :
    Has [] (lam t) (compact A) ↔ Has [] (lam t) A := by
  have u : rename (restore (span A) (indices A)) (compact A) = A :=
    undo fun _ e => restore_name _ e
  refine ⟨fun h => ?_,root a ((name_above _ _).down (Nat.sub_le _ _))
    (Nat.le_refl _) (.inl (name_above _ _))⟩
  have b : span (compact A) ≤ span A := Nat.le_of_eq (span_rename ..)
  rw [← u]
  exact root a ((restore_above _ _).down (Nat.sub_le _ _)) b (.inl (restore_above _ _)) h

theorem checked (g : TreeAt w (span A) 0 u) :
    Matching.checkRoot A u = true ↔ Has [] (lam u) A := by
  unfold Matching.checkRoot
  split
  · subst u; exact capTest_iff g (Nat.le_refl _)
  · exact Matching.test_iff g.normal

theorem compact_same (A : Ty) :
    Matching.counterexample (compact A) = Matching.counterexample A := by
  have s : span (compact A) = span A := span_rename ..
  rw [Matching.counterexample,Matching.counterexample,s]
  apply Constraint.scan_same
  intro u a
  have g := a.bound
  have b : TreeAt (span A) (span (compact A)) 0 u := by rw [s]; exact g
  have e := Bool.eq_iff_iff.mpr ((checked b).trans ((compact_iff g).trans (checked g).symm))
  rw [e]

def counterexample (A : Ty) := Quick.counterexample (compact A)

theorem counterexample_same (A : Ty) : counterexample A = Matching.counterexample A :=
  (Quick.counterexample_same _).trans (compact_same A)

end HP.Marker
