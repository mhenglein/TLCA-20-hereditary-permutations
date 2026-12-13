import HP.Trees
import HP.Extend

/-! Exhaustive refutation search at any width, including deeper positive markers. -/
namespace HP.Fixed
open Ty Tm Decision Coverage Family

def visit (n : Nat) : Nat → Nat → Visit Tm
  | 0, i, f => f (var i)
  | d+1, i, f =>
    (List.range (n+1)).findSome? fun m =>
    (orders m (List.range m)).findSome? fun xs =>
    product (visit n d) xs fun us => f (branch i m us)

theorem visit_ok (n d i : Nat) : Exhausts (visit n d i) (TreeAt n d i) := by
  induction d generalizing i with
  | zero =>
    constructor
    · intro f; simp [visit,TreeAt]
    · exact fun _ _ h => ⟨var i,rfl,h⟩
  | succ d ih =>
    constructor
    · intro f
      rw [visit]
      simp only [List.findSome?_eq_none_iff,List.mem_range,orders_iff List.length_range]
      constructor
      · rintro all u ⟨m,xs,us,le,p,h,rfl⟩
        exact ((product_ok ih xs).pass _).mp (all m (by omega) xs p) us h
      · intro all m lt xs p
        exact ((product_ok ih xs).pass _).mpr fun us h =>
          all _ ⟨m,xs,us,by omega,p,h,rfl⟩
    · intro f t h
      rw [visit] at h
      obtain ⟨m,b,k⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨xs,p,a⟩ := List.exists_of_findSome?_eq_some k
      obtain ⟨us,q,w⟩ := (product_ok ih xs).hit _ _ a
      exact ⟨_,⟨m,xs,us,Nat.le_of_lt_succ (List.mem_range.mp b),
        (orders_iff List.length_range).mp p,q,rfl⟩,w⟩

def search (A : Ty) (n : Nat) : Option Tm :=
  visit n (rank A) 0 fun u => if test (lam u) A then none else some (lam u)

theorem search_none : search A n = none ↔
    ∀ u, TreeAt n (rank A) 0 u → Has [] (lam u) A := by
  rw [search,(visit_ok _ _ _).pass]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro g
  rw [← test_iff (t := lam u) g.normal]
  simp

theorem search_some (h : search A n = some t) :
    Counter A t ∧ Normal t ∧ ∃ u, t = lam u ∧ TreeAt n (rank A) 0 u := by
  obtain ⟨u,g,e⟩ := (visit_ok _ _ _).hit _ _ h
  split at e
  · cases e
  · rename_i bad
    cases e
    exact ⟨⟨g.closed,g.finite,fun a => bad ((test_iff (t := lam u) g.normal).mpr a)⟩,g.normal,u,rfl,g⟩

theorem wider (h : search A r = none) (le : n ≤ r) : search A n = none :=
  search_none.mpr fun _ g => search_none.mp h _ (g.widen le)

/-- No polarity restriction. This is a sequence of finite checks. -/
theorem coverage_iff :
    (∀ t, Closed t → Hereditary t → Has [] t A) ↔ ∀ n, search A n = none := by
  rw [← common_iff, covers_iff]
  constructor
  · exact fun all _ => search_none.mpr fun _ g => all _ g.closed g.valid.1
  · intro all b _ h
    obtain ⟨n,u,g,a⟩ := normalize h
    exact a.lam.typed.mpr (search_none.mp (all n) u g)

/-- A given failure at any height yields a successful finite search. -/
theorem eventually (g : Hereditary t) (h : ¬ Has [] t A) :
    ∃ n u, search A n = some u := by
  obtain ⟨b,_,f,e⟩ := finite_representative (through_all g (rank A))
  obtain ⟨n,u,v,a⟩ := normalize f
  cases x : search A n with
  | none => exact (h ((e A (Nat.le_refl _)).mp
      (a.lam.typed.mpr (search_none.mp x u v)))).elim
  | some r => exact ⟨n,r,x⟩

theorem failure_iff :
    (∃ t, Closed t ∧ Hereditary t ∧ ¬ Has [] t A) ↔ ∃ n u, search A n = some u := by
  constructor
  · rintro ⟨_,_,g,h⟩; exact eventually g h
  · rintro ⟨_,u,h⟩
    obtain ⟨c,f,a⟩ := (search_some h).1
    exact ⟨u,c,f.hereditary,a⟩

/-- Use the previous positive solver before spending the supplied width budget. -/
def investigate (A : Ty) (n : Nat) : Answer :=
  match solve A with
  | .unsupported =>
    match search A n with
    | none => .unsupported
    | some t => .no t
  | a => a

theorem investigate_ok (A : Ty) (n : Nat) : Correct A (investigate A n) := by
  have g := solve_correct A
  unfold investigate
  cases x : solve A with
  | no | yes => rw [x] at g; exact g
  | unsupported =>
    rw [x] at g
    cases z : search A n with
    | none => exact g
    | some t => exact (search_some z).1

end HP.Fixed
