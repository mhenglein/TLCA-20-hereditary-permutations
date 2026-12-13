import HP.Alternatives

/-! The same finite disjunction without any polarity or width hypothesis. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

def depth : List Request → Nat
  | [] => 0
  | (X,Y)::as => max (Coverage.rank (.arr X Y)) (depth as)

theorem enough_depth (e : a ∈ xs) : Coverage.rank (.arr a.1 a.2) ≤ depth xs := by
  induction xs with
  | nil => cases e
  | cons x xs ih =>
    cases x
    rw [depth]
    rcases List.mem_cons.mp e with rfl|e
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih e) (Nat.le_max_right ..)

theorem normal_tree (g : TreeAt w d 0 t) : Tree 0 t := by
  obtain ⟨b,h,v⟩ := g.finite.hereditary
  cases h.lam_unique WH.refl
  exact v

theorem finite_profile (xs : List Request) (g : Tree 0 u) :
    ∃ w t, TreeAt w (depth xs) 0 t ∧ ∀ a ∈ xs, (accepts t a ↔ accepts u a) := by
  obtain ⟨b,_,v,e⟩ := Coverage.finite_representative
    (Coverage.through_all (t := lam u) ⟨u,.refl,g⟩ (depth xs))
  obtain ⟨w,t,h,s⟩ := normalize v
  refine ⟨w,t,h,?_⟩
  intro a k
  have p := s.lam.typed.symm.trans (e _ (enough_depth k))
  exact ⟨fun f => has_lam_arr (p.mp (.lam f)),fun f => has_lam_arr (p.mpr (.lam f))⟩

theorem closed_iff : Covers xs ↔
    ∀ t, Closed t → Hereditary t → ∃ a ∈ xs, Has [] t (.arr a.1 a.2) := by
  constructor
  · rintro tAll t _ ⟨b,w,g⟩
    obtain ⟨a,k,f⟩ := tAll b g
    exact ⟨a,k,(wh_iff w).mpr (.lam f)⟩
  · intro h u g
    obtain ⟨_,t,c,p⟩ := finite_profile xs g
    obtain ⟨a,k,f⟩ := h _ c.closed c.finite.hereditary
    exact ⟨a,k,(p a k).mp (has_lam_arr f)⟩

theorem one : Covers [(X,Y)] ↔ Common (.arr X Y) := by
  rw [closed_iff,Coverage.common_iff]
  simp

def probe (xs : List Request) (n : Nat) : Option Tm :=
  visit n (depth xs) 0 fun t => if succeeds t xs then none else some t

theorem probe_none : probe xs n = none ↔
    ∀ t, TreeAt n (depth xs) 0 t → ∃ a ∈ xs, accepts t a := by
  rw [probe,(visit_ok _ _ _).pass]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro g
  rw [← succeeds_iff g.normal]
  simp

theorem probe_some (h : probe xs n = some t) :
    TreeAt n (depth xs) 0 t ∧ ∀ a ∈ xs, ¬ accepts t a := by
  obtain ⟨u,c,e⟩ := (visit_ok _ _ _).hit _ _ h
  split at e
  · cases e
  · rename_i z
    cases e
    exact ⟨c,fun a k f => z ((succeeds_iff c.normal).mpr ⟨a,k,f⟩)⟩

theorem probes_iff : (∀ n, probe xs n = none) ↔ Covers xs := by
  constructor
  · intro h u g
    obtain ⟨w,t,c,p⟩ := finite_profile xs g
    obtain ⟨a,k,f⟩ := probe_none.mp (h w) t c
    exact ⟨a,k,(p a k).mp f⟩
  · exact fun h _ => probe_none.mpr fun _ c => h _ (normal_tree c)

theorem refute (g : Tree 0 u) (bad : ∀ a ∈ xs, ¬ accepts u a) :
    ∃ n, ∀ m, n ≤ m → ∃ t, probe xs m = some t := by
  obtain ⟨w,t,c,p⟩ := finite_profile xs g
  refine ⟨w,fun m le => ?_⟩
  cases h : probe xs m with
  | some => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨a,k,f⟩ := probe_none.mp h t (c.widen le)
    exact (bad a k ((p a k).mp f)).elim

end HP.Joint
