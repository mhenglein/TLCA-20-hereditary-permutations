import HP.Universal

/-! Width is best possible as a function of span. Separately, the
    sufficient marker for a common type can ignore embedded indices. -/
namespace HP.Deep
open Decision Fixed Family Coverage Tm

def exposedDepth : Ty → Nat
  | .p j => j+1
  | .meet A B => max (exposedDepth A) (exposedDepth B)
  | _ => 0

theorem exposed_le (q : Proj path A (.p d)) : d+1 ≤ exposedDepth A := by
  induction path generalizing A with
  | nil => cases q; exact Nat.le_refl _
  | cons b path ih =>
    cases q with
    | fst h => exact Nat.le_trans (ih h) (Nat.le_max_left ..)
    | snd h => exact Nat.le_trans (ih h) (Nat.le_max_right ..)

def depthBound (A : Ty) := min (rank A) (max (span A) (exposedDepth A))

theorem suffices_depth (h : Common A) (p : Test (depthBound A) t) : Has [] t A := by
  unfold depthBound at p
  by_cases b : rank A ≤ max (span A) (exposedDepth A)
  · rw [Nat.min_eq_left b] at p
    exact common_forces h p
  rw [Nat.min_eq_right (by omega)] at p
  obtain ⟨u,c,f⟩ := prefix_repr (p.reduceDepth (Nat.le_max_left ..))
  exact f A (Nat.le_refl _)
    (fun d _ a => depth_iff.mpr (p.reduceDepth
      (Nat.le_trans (exposed_le a) (Nat.le_max_right ..))))
    (h _ c.bound.closed c.bound.finite)

theorem smaller_marker :
    Common A ↔ ∀ t, Has [] t (.p (depthBound A - 1)) → Has [] t A := by
  constructor
  · exact fun h _ p => suffices_depth h ((depth_iff.mp p).reduceDepth (by omega))
  · exact fun h t _ f => h t (characterization.mp f.hereditary _)

theorem window_all (g : TreeAt k d 0 u) : Has [] (lam u) (window k) := by
  cases d with
  | zero =>
    change u = var 0 at g
    subst u
    exact .lam (.var rfl)
  | succ d =>
    obtain ⟨m,xs,ts,b,p,c,rfl⟩ := g
    have e := c.length_eq.symm.trans (p.length_eq.trans List.length_range)
    unfold branch
    rw [Nat.zero_add]
    exact (arity_iff (heads m m ts) e).mpr b

theorem sharp (k : Nat) :
    span (window k) = k+1 ∧ rank (window k) = 2 ∧
    (∀ d u, TreeAt k d 0 u → Has [] (lam u) (window k)) ∧
    TreeAt (k+1) 1 0 (cap 0 (k+1)) ∧ ¬ Has [] (lam (cap 0 (k+1))) (window k) := by
  have a : span (slots k) = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [slots,span,ih]
  refine ⟨by simp [window,span,a],window_rank k,fun _ _ h => window_all h,
    ⟨_,_,_,Nat.le_refl _,.refl _,variables _ _ _,rfl⟩,?_⟩
  unfold cap branch
  rw [Nat.zero_add]
  exact fun h => Nat.not_succ_le_self k ((wide_iff _ _).mp h)

end HP.Deep
