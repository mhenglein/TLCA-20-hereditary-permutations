import HP.Bounded

/-! Search compact trees without constructing the list of all trees.
    A visitor returns a witness on failure and none to continue. -/
namespace HP.Decision
open Tm

section
variable {α : Type} [BEq α]

/-- Pick a label and delete exactly one occurrence before continuing. -/
def orders : Nat → List α → List (List α)
  | 0, _ => [[]]
  | m+1, xs => xs.eraseDups.flatMap fun j =>
      (orders m (xs.erase j)).map (List.cons j)

variable [LawfulBEq α]

/-- Direct proof for decidable labels. This avoids a choice dependency
    in the general library lemma for erasing a list member. -/
theorem take_label {xs : List α} {j : α} (e : j ∈ xs) : xs.Perm (j::xs.erase j) := by
  induction xs with
  | nil => cases e
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases b : (x == j) = true
    · rw [if_pos b,beq_iff_eq.mp b]
    · rw [if_neg b]
      have q := ih ((List.mem_cons.mp e).resolve_left (fun d => b (beq_iff_eq.mpr d.symm)))
      exact (q.cons x).trans (.swap _ _ _)

theorem tail_len {xs : List α} {j : α} (e : j ∈ xs) (a : xs.length = m+1) :
    (xs.erase j).length = m :=
  Nat.succ.inj ((take_label e).length_eq.symm.trans a)

theorem orders_iff {xs ys : List α} (len : xs.length = m) :
    ys ∈ orders m xs ↔ List.Perm ys xs := by
  induction m generalizing xs ys with
  | zero =>
    cases List.eq_nil_of_length_eq_zero len
    simp [orders]
  | succ m ih =>
    rw [orders,List.mem_flatMap]
    simp only [List.mem_eraseDups]
    constructor
    · rintro ⟨j,h,g⟩
      obtain ⟨zs,e,rfl⟩ := List.mem_map.mp g
      exact (((ih (tail_len h len)).mp e).cons j).trans (take_label h).symm
    · intro p
      cases ys with
      | nil => exact (Nat.succ_ne_zero _ (p.length_eq.trans len).symm).elim
      | cons j js =>
        have e : j ∈ xs := p.mem_iff.mp List.mem_cons_self
        have q := (p.trans (take_label e)).cons_inv
        exact ⟨j,e,List.mem_map.mpr ⟨js,(ih (tail_len e len)).mpr q,rfl⟩⟩

end

abbrev Visit (α : Type) := (α → Option Tm) → Option Tm

/-- Nothing was reported precisely if every visitor returned none.
    Any witness reported comes from visiting an actual member. -/
structure Exhausts (run : Visit α) (P : α → Prop) : Prop where
  pass : ∀ f, run f = none ↔ ∀ a, P a → f a = none
  hit : ∀ f t, run f = some t → ∃ a, P a ∧ f a = some t

def product (gen : Nat → Visit Tm) : List Nat → Visit (List Tm)
  | [], f => f []
  | j::js, f => gen j fun u => product gen js fun us => f (u::us)

theorem product_ok (g : ∀ j, Exhausts (gen j) (R j)) (xs : List Nat) :
    Exhausts (product gen xs) (PairwiseRel R xs) := by
  induction xs with
  | nil =>
    constructor
    · intro f
      constructor
      · intro e us v
        cases v
        exact e
      · exact fun h => h _ .nil
    · exact fun _ _ h => ⟨[],.nil,h⟩
  | cons j js ih =>
    constructor
    · intro f
      rw [product,(g j).pass]
      constructor
      · intro h us v
        cases v with
        | cons a b => exact (ih.pass _).mp (h _ a) _ b
      · intro h u a
        exact (ih.pass _).mpr fun _ b => h _ (.cons a b)
    · intro f t h
      rw [product] at h
      obtain ⟨u,a,e⟩ := (g j).hit _ _ h
      obtain ⟨us,b,r⟩ := ih.hit _ _ e
      exact ⟨u::us,.cons a b,r⟩

/-- Visit the cap first. At all smaller arities stream the Cartesian
    product of the choices for the children of each permutation. -/
def walk : Nat → Nat → Visit Tm
  | 0, i, f => f (var i)
  | n+1, i, f =>
    (f (cap i (n+1))).orElse fun _ =>
    (List.range (n+1)).findSome? fun m =>
    (orders m (List.range m)).findSome? fun xs =>
    product (walk n) xs fun us => f (branch i m us)

theorem alt_none {x : Option Tm} {g : Unit → Option Tm} :
    x.orElse g = none ↔ x = none ∧ g () = none := by cases x <;> simp

theorem alt_hit {x : Option Tm} {g : Unit → Option Tm}
    (e : x.orElse g = some t) : x = some t ∨ g () = some t := by
  cases x with
  | none => exact .inr e
  | some => exact .inl e

theorem walk_ok (n i : Nat) : Exhausts (walk n i) (Compact n i) := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro f; simp [walk,Compact]
    · exact fun _ _ h => ⟨var i,rfl,h⟩
  | succ n ih =>
    constructor
    · intro f
      rw [walk,alt_none]
      simp only [List.findSome?_eq_none_iff,List.mem_range,orders_iff List.length_range]
      constructor
      · rintro ⟨first,all⟩ u c
        rw [Compact] at c
        rcases c with rfl | ⟨m,xs,us,le,p,h,rfl⟩
        · exact first
        · exact ((product_ok ih xs).pass _).mp (all m (by omega) xs p) us h
      · intro all
        refine ⟨all _ (.inl rfl),?_⟩
        intro m lt xs p
        exact ((product_ok ih xs).pass _).mpr fun us h =>
          all _ (.inr ⟨m,xs,us,by omega,p,h,rfl⟩)
    · intro f t h
      rw [walk] at h
      rcases alt_hit h with e|e
      · exact ⟨_,.inl rfl,e⟩
      obtain ⟨m,b,k⟩ := List.exists_of_findSome?_eq_some e
      obtain ⟨xs,p,a⟩ := List.exists_of_findSome?_eq_some k
      obtain ⟨us,q,w⟩ := (product_ok ih xs).hit _ _ a
      refine ⟨_,.inr ⟨m,xs,us,?_,(orders_iff List.length_range).mp p,q,rfl⟩,w⟩
      exact Nat.le_of_lt_succ (List.mem_range.mp b)

end HP.Decision
