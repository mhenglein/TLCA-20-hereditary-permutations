import HP.Shared

/-! Simultaneous decision for a finite disjunction of child judgments. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

abbrev Request := Ty × Ty

def accepts (u : Tm) (a : Request) := Has [a.1] u a.2

/-- Different trees may use different members of the list. -/
def Covers (xs : List Request) := ∀ u, Tree 0 u → ∃ a ∈ xs, accepts u a

def fits (a : Request) : Bool :=
  safe false a.1 || safe true a.2 ||
  (clearTags false a.1 && clearTags true a.2) ||
  (permit false a.1 && permit true a.2)

def allowance (a : Request) := max (span a.1) (span a.2) + 1

def budget : List Request → Nat
  | [] => 0
  | a::as => max (allowance a) (budget as)

theorem enough (e : a ∈ xs) : allowance a ≤ budget xs := by
  induction xs with
  | nil => cases e
  | cons x xs ih =>
    rw [budget]
    rcases List.mem_cons.mp e with rfl|e
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih e) (Nat.le_max_right ..)

theorem fits_limits (g : fits a = true) (b : allowance a ≤ n) :
    ∃ s, Slot s [a.1] 0 n ∧ Limits s.flip true n a.2 := by
  unfold allowance at b
  have l : span a.1 < n := by omega
  have r : span a.2 < n := by omega
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true] at g
  rcases g with ((u|v)|⟨x,y⟩)|⟨x,y⟩
  · exact ⟨.fixed,⟨_,rfl,l,safe_iff.mp u⟩,.inl r⟩
  · exact ⟨.flexible,⟨_,rfl,.inl l⟩,r,safe_iff.mp v⟩
  · exact ⟨.clean,⟨_,rfl,l,x⟩,r,y⟩
  · exact ⟨.first,⟨_,rfl,l,x⟩,r,y⟩

theorem compact_tree (g : Compact n 0 t) : Tree 0 t := by
  obtain ⟨b,h,v⟩ := g.finite.hereditary
  cases h.lam_unique WH.refl
  exact v

theorem profile (s : xs.all fits = true) (g : Tree 0 u) :
    ∃ t, Compact (budget xs) 0 t ∧ ∀ a ∈ xs, (accepts t a ↔ accepts u a) := by
  obtain ⟨t,c,p⟩ := shared ((tree_iff.mp g (budget xs)).reduceDepth (Nat.le_succ _))
  refine ⟨t,c,?_⟩
  intro a e
  obtain ⟨m,f,b⟩ := fits_limits (List.all_eq_true.mp s _ e) (enough e)
  exact p m _ f _ b

def succeeds (t : Tm) (xs : List Request) : Bool :=
  xs.any fun a => test (lam t) (.arr a.1 a.2)

theorem succeeds_iff (g : Normal t) :
    succeeds t xs = true ↔ ∃ a ∈ xs, accepts t a := by
  rw [succeeds,List.any_eq_true]
  constructor
  · rintro ⟨a,e,h⟩
    exact ⟨a,e,has_lam_arr (test_sound h)⟩
  · rintro ⟨a,e,h⟩
    exact ⟨a,e,(test_iff (t := lam t) g).mpr (.lam h)⟩

def miss (xs : List Request) : Option Tm :=
  walk (budget xs) 0 fun u => if succeeds u xs then none else some u

def covers (xs : List Request) := (miss xs).isNone

theorem miss_iff (s : xs.all fits = true) : miss xs = none ↔ Covers xs := by
  rw [miss,(walk_ok _ _).pass]
  constructor
  · intro h u g
    obtain ⟨t,c,p⟩ := profile s g
    have k : succeeds t xs = true := by simpa using h t c
    obtain ⟨a,e,r⟩ := (succeeds_iff (compact_normal c)).mp k
    exact ⟨a,e,(p _ e).mp r⟩
  · intro h t c
    rw [if_pos ((succeeds_iff (compact_normal c)).mpr (h t (compact_tree c)))]

theorem miss_some (h : miss xs = some t) :
    Tree 0 t ∧ Closed (lam t) ∧ FiniteHP (lam t) ∧ ∀ a ∈ xs, ¬ accepts t a := by
  obtain ⟨u,c,e⟩ := (walk_ok _ _).hit _ _ h
  split at e
  · cases e
  · rename_i f
    cases e
    exact ⟨compact_tree c,c.closed,c.finite,
      fun a k y => f ((succeeds_iff (compact_normal c)).mpr ⟨a,k,y⟩)⟩

theorem covers_iff (s : xs.all fits = true) : covers xs = true ↔ Covers xs :=
  Option.isNone_iff_eq_none.trans (miss_iff s)

def decideAlternatives (xs : List Request) (s : xs.all fits = true) :
    Decidable (Covers xs) := decidable_of_iff (covers xs = true) (covers_iff s)

/-- If the head has no positive marker obligations, all goal lists work. -/
def goals (X : Ty) (ys : List Ty) : List Request := ys.map fun Y => (X,Y)

theorem goals_ok (s : Safe false X) (ys : List Ty) : (goals X ys).all fits = true := by
  apply List.all_eq_true.mpr
  intro a e
  obtain ⟨Y,_,rfl⟩ := List.mem_map.mp e
  simp [fits,safe_iff.mpr s]

theorem goals_iff : Covers (goals X ys) ↔ ∀ u, Tree 0 u → ∃ Y ∈ ys, Has [X] u Y := by
  constructor
  · intro h u a
    obtain ⟨p,e,b⟩ := h u a
    obtain ⟨Y,m,rfl⟩ := List.mem_map.mp e
    exact ⟨Y,m,b⟩
  · intro h u a
    obtain ⟨Y,m,b⟩ := h u a
    exact ⟨_,List.mem_map.mpr ⟨Y,m,rfl⟩,b⟩

def decideGoals (X : Ty) (s : Safe false X) (ys : List Ty) :
    Decidable (∀ u, Tree 0 u → ∃ Y ∈ ys, Has [X] u Y) :=
  decidable_of_iff (covers (goals X ys) = true) ((covers_iff (goals_ok s ys)).trans goals_iff)

end HP.Joint
