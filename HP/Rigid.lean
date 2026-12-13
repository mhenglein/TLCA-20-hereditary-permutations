import HP.WidthSearch

/-! If every intersection is positive, a head declaration has a unique
    list of domains for any successful nontrivial use. -/
namespace HP.Uniform
open Ty Tm Decision Fixed

/-- The sign is positive at the target and flips in arrow domains. -/
def positive (sign : Bool) : Ty → Bool
  | .arr X Y => positive (!sign) X && positive sign Y
  | .meet X Y => sign && positive sign X && positive sign Y
  | _ => true

abbrev Rigid (X : Ty) := positive false X = true
abbrev Demand (X : Ty) := positive true X = true

theorem rigid_arr : Rigid (.arr X Y) ↔ Demand X ∧ Rigid Y := Bool.and_eq_true_iff
theorem demand_arr : Demand (.arr X Y) ↔ Rigid X ∧ Demand Y := Bool.and_eq_true_iff

theorem demand_meet : Demand (.meet X Y) ↔ Demand X ∧ Demand Y := by
  simp [Demand,positive]

theorem only_part (r : Rigid X) (c : C ∈ parts X) : X = C := by
  cases X with
  | top => cases c
  | meet => cases r
  | _ => exact (List.mem_singleton.mp c).symm

theorem tails (a : Rigid (arrows ds X)) : Rigid X := by
  induction ds with
  | nil => exact a
  | cons _ _ ih => exact ih (rigid_arr.mp a).2

theorem demands (a : Rigid (arrows ds X)) (s : span (arrows ds X) < n+1)
    (e : Y ∈ ds) : Demand Y ∧ span Y < n := by
  induction ds with
  | nil => cases e
  | cons T ts ih =>
    rw [arrows_cons,span] at s
    obtain ⟨l,r⟩ := rigid_arr.mp a
    rcases List.mem_cons.mp e with rfl|m
    · exact ⟨l,by omega⟩
    exact ih r (by omega) m

/-- Result components cannot hide an alternative arrow on a rigid spine. -/
theorem forced (r : Rigid X) (v : Γ[i]? = some X)
    (h : Has Γ (apps (var i) us) A) (c : C ∈ parts A) :
    ∃ ds, X = arrows ds C ∧ PairwiseRel (Has Γ) us ds := by
  induction us using snocInd generalizing A C with
  | nil =>
    change Has Γ (var i) A at h
    rcases origins h c with ⟨_,_,z,k,p⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    cases Option.some.inj (v.symm.trans k)
    exact ⟨[],only_part r p,.nil⟩
  | snoc us u ih =>
    rw [apps_single] at h
    rcases origins h c with ⟨_,_,z,_⟩|⟨_,_,Y,Z,z,m,q,p⟩|⟨_,z⟩ <;> cases z
    obtain ⟨ds,w,b⟩ := ih m List.mem_cons_self
    subst X
    cases only_part (rigid_arr.mp (tails r)).2 p
    exact ⟨ds ++ [Y],by rw [arrows_append]; rfl,b.snoc q⟩

theorem same_inputs (h : arrows xs X = arrows ys X) (e : xs.length = ys.length) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero e.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => cases e
    | cons y ys =>
      obtain ⟨rfl,g⟩ := Ty.arr.inj h
      exact congrArg _ (ih g (Nat.succ.inj e))

theorem leaf (i : Nat) : Compact n i (var i) := by
  cases n with
  | zero => rfl
  | succ => exact .inr ⟨0,[],[],Nat.zero_le _,.nil,.nil,rfl⟩

theorem leaves (xs : List Nat) : PairwiseRel (Compact n) xs (xs.map var) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (leaf x) ih

def Slot (Γ : List Ty) (n i : Nat) : Prop :=
  ∃ X, Γ[i]? = some X ∧ Rigid X ∧ span X < n

def Expand (n : Nat) : Prop := ∀ {Γ i Y}, Slot Γ n i → Demand Y → span Y < n →
  (∀ t, Compact n i t → Has Γ t Y) → ∀ {w d t}, TreeAt w d i t → Has Γ t Y

/-- A fixed list of demands lets us vary one child at a time. -/
theorem each (step : Expand n) (a : PairwiseRel (TreeAt w d) xs ts)
    (s : ∀ i ∈ xs, Slot Γ n i) (q : ∀ Y ∈ ds, Demand Y ∧ span Y < n)
    (h : ∀ us, PairwiseRel (Compact n) xs us → PairwiseRel (Has Γ) us ds) :
    PairwiseRel (Has Γ) ts ds := by
  induction a generalizing ds with
  | nil => exact h _ .nil
  | @cons j t xs ts b _ ih =>
    have v := h _ (leaves _)
    cases ds with
    | nil => cases v
    | cons Y ds =>
      obtain ⟨g,l⟩ := q _ List.mem_cons_self
      apply PairwiseRel.cons
      · apply step (s _ List.mem_cons_self) g l _ b
        intro u c
        cases h _ (.cons c (leaves _)) with
        | cons z => exact z
      · apply ih (fun _ e => s _ (List.mem_cons_of_mem _ e))
          (fun _ e => q _ (List.mem_cons_of_mem _ e))
        intro us c
        cases h _ (.cons (leaf j) c) with
        | cons _ z => exact z

theorem spine (step : Expand n) (a : PairwiseRel (TreeAt w d) xs ts)
    (s : ∀ i ∈ xs, Slot Γ n i) (head : Slot Γ (n+1) i)
    (h : ∀ us, PairwiseRel (Compact n) xs us → Has Γ (apps (var i) us) A) :
    Has Γ (apps (var i) ts) A := by
  obtain ⟨X,v,r,b⟩ := head
  apply from_parts
  intro C e
  obtain ⟨ds,g,f⟩ := forced r v (h _ (leaves _)) e
  subst X
  apply use_args (.var v)
  apply each step a s (fun _ m => demands r b m)
  intro us p
  obtain ⟨ys,z,y⟩ := forced r v (h us p) e
  have eq : ds.length = ys.length := by
    rw [← f.length_eq,List.length_map,← y.length_eq,p.length_eq]
  cases same_inputs z eq
  exact y

end HP.Uniform
