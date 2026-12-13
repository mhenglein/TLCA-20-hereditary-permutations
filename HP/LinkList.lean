import HP.Short

namespace HP.Fixed

open Ty

/-! A finite list of all links with bounded width and bounded tags. -/

def words {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (words xs n).map (List.cons x)

def upto {α : Type} (xs : List α) (w : Nat) : List (List α) :=
  (List.range (w+1)).flatMap (words xs)

def separated (k : Nat) : List Link → Bool
  | [] => true
  | x::xs =>
      (!(tagsOf x).contains k) &&
        (xs.all fun y => (tagsOf x).all fun j => !(tagsOf y).contains j) &&
        separated k xs

theorem separated_iff (k : Nat) (xs : List Link) :
    separated k xs = true ↔ Separate k xs := by
  induction xs with
  | nil => simp [separated,Separate]
  | cons x xs ih =>
    simp [separated,Separate,ih,List.pairwise_cons,List.all_eq_true]
    constructor
    · rintro ⟨⟨hx,hp⟩,hf,hr⟩
      exact ⟨⟨hx,hf⟩,hp,hr⟩
    · rintro ⟨⟨hx,hf⟩,hp,hr⟩
      exact ⟨⟨hx,hp⟩,hf,hr⟩

def links (w K : Nat) : Nat → List Link
  | 0 => [(.top,.top)]
  | d+1 =>
      (List.range K).flatMap fun k =>
        ((upto (links w K d) w).filter (separated k)).flatMap fun xs =>
          (Decision.orders xs.length xs).map fun ys =>
            (arrows (ys.map Prod.snd) (.q k), arrows (xs.map Prod.fst) (.q k))

theorem words_members {α : Type} {base : List α} {n : Nat} {ys : List α}
    (h : ys ∈ words base n) : ∀ x ∈ ys, x ∈ base := by
  induction n generalizing ys with
  | zero =>
    have e : ys = [] := by simpa [words] using h
    subst ys
    simp
  | succ n ih =>
    rw [words,List.mem_flatMap] at h
    obtain ⟨x,hx,hz⟩ := h
    obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp hz
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    · exact ih hzs y hy

theorem words_length {α : Type} {base ys : List α}
    (e : ys ∈ words base n) : ys.length = n := by
  induction n generalizing ys with
  | zero => simp [words] at e; simp [e]
  | succ n ih =>
    obtain ⟨_,_,a⟩ := List.mem_flatMap.mp e
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp a
    exact congrArg Nat.succ (ih m)

theorem upto_members {α : Type} {base : List α} {w : Nat} {ys : List α}
    (h : ys ∈ upto base w) : ∀ x ∈ ys, x ∈ base := by
  rw [upto,List.mem_flatMap] at h
  obtain ⟨n,hn,hz⟩ := h
  exact words_members hz

theorem words_mem {α : Type} {base ys : List α}
    (h : ∀ x ∈ ys, x ∈ base) : ys ∈ words base ys.length := by
  induction ys with
  | nil => simp [words]
  | cons x ys ih =>
    rw [List.length_cons,words,List.mem_flatMap]
    refine ⟨x,h x (by simp),?_⟩
    apply List.mem_map.mpr
    exact ⟨ys,ih (fun y hy => h y (by simp [hy])),rfl⟩

theorem upto_mem {α : Type} {base ys : List α} {w : Nat}
    (h : ∀ x ∈ ys, x ∈ base) (len : ys.length ≤ w) : ys ∈ upto base w := by
  rw [upto,List.mem_flatMap]
  refine ⟨ys.length,?_,words_mem h⟩
  exact List.mem_range.mpr (Nat.lt_succ_of_le len)

theorem links_zero (w K : Nat) : (Ty.top,Ty.top) ∈ links w K 0 := by
  simp [links]

theorem links_short {w K d : Nat} {X Y : Ty}
    (h : (X,Y) ∈ links w K d) : Short w K d X Y := by
  induction d generalizing X Y with
  | zero =>
    have e : (X,Y) = (Ty.top,Ty.top) := by simpa [links] using h
    cases e
    exact .zero
  | succ d ih =>
    rw [links,List.mem_flatMap] at h
    obtain ⟨k,hk,h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨xs,hxs,h⟩ := h
    obtain ⟨ys,hys,hxy⟩ := List.mem_map.mp h
    obtain ⟨hxs,hsep⟩ := List.mem_filter.mp hxs
    have sep : Separate k xs := (separated_iff k xs).mp hsep
    have all : ∀ x ∈ xs, x ∈ links w K d := upto_members hxs
    have hx : arrows (ys.map Prod.snd) (.q k) = X := congrArg Prod.fst hxy
    have hy : arrows (xs.map Prod.fst) (.q k) = Y := congrArg Prod.snd hxy
    subst X
    subst Y
    apply Short.next
    · exact fun x hx => ih (all x hx)
    · exact sep
    · exact (Decision.orders_iff rfl).mp hys
    · obtain ⟨n,v,e⟩ := List.mem_flatMap.mp hxs
      have l := List.mem_range.mp v
      rw [words_length e]
      exact Nat.le_of_lt_succ l
    · exact List.mem_range.mp hk

theorem links_next {w K d k : Nat} {xs ys : List Link}
    (all : ∀ x ∈ xs, x ∈ links w K d)
    (sep : Separate k xs)
    (p : ys.Perm xs)
    (len : xs.length ≤ w)
    (lt : k < K) :
    (arrows (ys.map Prod.snd) (.q k), arrows (xs.map Prod.fst) (.q k)) ∈
      links w K (d+1) := by
  rw [links,List.mem_flatMap]
  refine ⟨k,List.mem_range.mpr lt,?_⟩
  rw [List.mem_flatMap]
  refine ⟨xs,?_,?_⟩
  · apply List.mem_filter.mpr
    exact ⟨upto_mem all len,(separated_iff k xs).mpr sep⟩
  · apply List.mem_map.mpr
    exact ⟨ys,(Decision.orders_iff rfl).mpr p,rfl⟩

theorem links_iff : (X,Y) ∈ links w K d ↔ Short w K d X Y := by
  refine ⟨links_short,fun h => ?_⟩
  induction h with
  | zero => exact links_zero _ _
  | next _ s p len lt ih => exact links_next ih s p len lt

theorem Short.rel (h : Short w K d X Y) : Rel d X Y := by
  induction h with
  | zero => exact .zero
  | next _ s p _ _ ih => exact .next ih s p

end HP.Fixed
