import HP.Rebase

/-! A finite test set. At the root use no extra width. Below the root
    allow one extra slot for the two adjacent levels of a link. -/
namespace HP.Deep
open Tm Decision Fixed

def Basis : Nat → Nat → Nat → Tm → Prop
  | 0, _, i, u => u = var i
  | n+1, e, i, u => u = cap i (n+1+e) ∨
      ∃ m js us, m < n+1+e ∧ js.Perm (List.range m) ∧
        PairwiseRel (Basis n 1) js us ∧ u = branch i m us

theorem variables (n d : Nat) (js : List Nat) :
    PairwiseRel (TreeAt n d) js (js.map var) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    refine .cons ?_ ih
    cases d with
    | zero => rfl
    | succ => exact ⟨0,[],[],Nat.zero_le _,.nil,.nil,rfl⟩

theorem Basis.bound (g : Basis n e i u) : TreeAt (n+e) n i u := by
  induction n generalizing e i u with
  | zero => exact g
  | succ n ih =>
    rcases g with rfl|⟨m,js,us,b,p,c,rfl⟩
    · exact ⟨_,_,_,Nat.le_refl _,.refl _,variables _ _ _,rfl⟩
    · exact ⟨m,js,us,Nat.le_of_lt b,p,c.mono fun _ _ a => (ih a).widen (by omega),rfl⟩

def scan : Nat → Nat → Nat → Visit Tm
  | 0, _, i, f => f (var i)
  | n+1, e, i, f =>
    (f (cap i (n+1+e))).orElse fun _ =>
    (List.range (n+1+e)).findSome? fun m =>
    (orders m (List.range m)).findSome? fun xs =>
    product (scan n 1) xs fun us => f (branch i m us)

theorem scan_ok (n e i : Nat) : Exhausts (scan n e i) (Basis n e i) := by
  induction n generalizing e i with
  | zero =>
    constructor
    · intro f; simp [scan,Basis]
    · exact fun _ _ h => ⟨var i,rfl,h⟩
  | succ n ih =>
    constructor
    · intro f
      rw [scan,alt_none]
      simp only [List.findSome?_eq_none_iff,List.mem_range,orders_iff List.length_range]
      constructor
      · rintro ⟨first,all⟩ u c
        rcases c with rfl | ⟨m,xs,us,le,p,h,rfl⟩
        · exact first
        · exact ((product_ok (ih 1) xs).pass _).mp (all m le xs p) us h
      · intro all
        refine ⟨all _ (.inl rfl),?_⟩
        intro m lt xs p
        exact ((product_ok (ih 1) xs).pass _).mpr fun us h =>
          all _ (.inr ⟨m,xs,us,lt,p,h,rfl⟩)
    · intro f t h
      rw [scan] at h
      rcases alt_hit h with a|a
      · exact ⟨_,.inl rfl,a⟩
      obtain ⟨m,b,k⟩ := List.exists_of_findSome?_eq_some a
      obtain ⟨xs,p,a⟩ := List.exists_of_findSome?_eq_some k
      obtain ⟨us,q,w⟩ := (product_ok (ih 1) xs).hit _ _ a
      exact ⟨_,.inr ⟨m,xs,us,List.mem_range.mp b,(orders_iff List.length_range).mp p,q,rfl⟩,w⟩

end HP.Deep
