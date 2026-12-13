import HP.Prune

/-! Bound the size of every related pair after applying a global set of keys. -/
namespace HP.Fixed
open Ty Decision

inductive Short (w K : Nat) : Nat → Ty → Ty → Prop where
  | zero : Short w K 0 .top .top
  | next {xs ys : List Link} {d k : Nat} :
      (∀ x ∈ xs, Short w K d x.1 x.2) → Separate k xs → ys.Perm xs →
      xs.length ≤ w → k < K →
      Short w K (d+1) (arrows (ys.map Prod.snd) (.q k)) (arrows (xs.map Prod.fst) (.q k))

theorem span_chain (h : ∀ A ∈ xs, span A ≤ m) : span (arrows xs (.q k)) ≤ m + xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons A xs ih =>
    have q := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have g := h A List.mem_cons_self
    rw [arrows_cons,span,List.length_cons]
    omega

theorem Short.depth (r : Short w K d X Y) : span X ≤ d*w ∧ span Y ≤ d*w := by
  induction r with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @next xs ys d k _ _ p len _ ih =>
    rw [Nat.succ_mul]
    constructor
    · apply Nat.le_trans (span_chain (m := d*w) ?_)
      · rw [List.length_map,p.length_eq]; omega
      intro T e
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp e
      exact (ih x (p.mem_iff.mp h)).2
    · apply Nat.le_trans (span_chain (m := d*w) ?_)
      · rw [List.length_map]; omega
      intro T e
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp e
      exact (ih x h).1

/-- At depth one all children are top. They need not have distinct names. -/
theorem short_row (l : a ≤ w) (h : k < K) : Short w K 1 (row k a) (row k a) := by
  let xs : List Link := List.replicate a (.top,.top)
  have e : arrows (xs.map Prod.fst) (.q k) = row k a ∧
      arrows (xs.map Prod.snd) (.q k) = row k a := by
    unfold xs
    clear l
    induction a with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      simp only [List.replicate_succ,List.map_cons,arrows_cons,row,ih.1,ih.2,and_self] <;> trivial
  have f (x : Link) (m : x ∈ xs) : x = (.top,.top) := (List.mem_replicate.mp m).2
  have s : Separate k xs := by
    constructor
    · intro x m; rw [f x m]; simp [tagsOf,Ty.tags]
    · suffices g : ∀ ys : List Link, (∀ y ∈ ys, y = (.top,.top)) →
          ys.Pairwise (fun x y => ∀ j ∈ tagsOf x, j ∉ tagsOf y) from g xs f
      intro ys
      induction ys with
      | nil => exact fun _ => .nil
      | cons y ys ih =>
        intro u
        exact List.pairwise_cons.mpr ⟨fun _ _ => by
          rw [u y (by simp)]; simp [tagsOf,Ty.tags], ih (fun x z => u x (by simp [z]))⟩
  have r := Short.next (w := w) (d := 0)
    (fun x m => by rw [f x m]; exact .zero) s (List.Perm.refl xs)
    (by simpa [xs] using l) h
  simpa [e.1,e.2] using r

def slotsKept (C : List Nat) (n : Nat) :=
  (List.range n).filter (fun i => decide (i ∈ C))

theorem range_distinct (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    apply List.perm_append_comm.nodup
    exact List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl _ (List.mem_range.mp e),ih⟩

theorem slots_le (C : List Nat) (n : Nat) : (slotsKept C n).length ≤ C.length := by
  apply distinct_bound
  · exact (range_distinct n).filter _
  intro i m
  exact of_decide_eq_true (List.mem_filter.mp m).2

theorem row_shape (k n : Nat) : result (row k n) = k ∧ arity (row k n) = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨ih.1,congrArg Nat.succ ih.2⟩

theorem thin_row (k n : Nat) :
    thin b C (row k n) = row (name b C k) (slotsKept C n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row,thin,key,(row_shape k n).2,ih]
    unfold slotsKept at *
    rw [List.range_succ,List.filter_append]
    by_cases h : n ∈ C
    · simp [h,row,thin]
    · simp [h]

def keep (C : List Nat) (x : Link) := decide (result x.1 ∈ C)
def shrink (b : Nat) (C : List Nat) (xs : List Link) :=
  (xs.filter (keep C)).map (duo b C)

theorem kept {xs : List Link} (e : x ∈ xs.filter (keep C)) : x ∈ xs ∧ result x.1 ∈ C :=
  ⟨(List.mem_filter.mp e).1,of_decide_eq_true (List.mem_filter.mp e).2⟩

theorem filter_size (a : ∀ x ∈ xs, Rel (d+1) x.1 x.2) (s : Separate k xs) :
    (shrink b C xs).length ≤ C.length := by
  let f (x : Link) := result x.1
  have distinct : ((xs.filter (keep C)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (s.2.filter (keep C)).imp_of_mem
    intro x y hx hy z e
    have l := (linked_heads (a x (kept hx).1)).2.1
    have r := (linked_heads (a y (kept hy).1)).2.1
    have q : result x.1 = result y.1 := e
    exact z _ (List.mem_append_left _ l) (List.mem_append_left _ (q.symm ▸ r))
  have upper : (xs.filter (keep C)).map f ⊆ C := by
    intro j m
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp m
    exact (kept v).2
  simpa only [shrink,List.length_map] using distinct_bound distinct upper

theorem separated_filter (s : Separate k xs) :
    Separate (name b C k) (shrink b C xs) :=
  separate_duo ⟨fun x m => s.1 x (kept m).1,s.2.filter _⟩

theorem thin_left (a : ∀ x ∈ xs, Rel (d+1) x.1 x.2) :
    thin b C (arrows (xs.map Prod.fst) (.q k)) =
      arrows ((shrink b C xs).map Prod.fst) (.q (name b C k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := linked_heads (a x List.mem_cons_self)
    rw [List.map_cons,arrows_cons,thin,tagged_key h.2.2.1,
      ih (fun _ m => a _ (List.mem_cons_of_mem _ m))]
    unfold shrink
    rw [List.filter_cons]
    by_cases e : result x.1 ∈ C <;> simp only [keep,e,decide_true,decide_false,
      if_true,if_false,Bool.false_eq_true,List.map_cons,arrows_cons] <;> rfl

theorem thin_right (a : ∀ x ∈ xs, Rel (d+1) x.1 x.2) :
    thin b C (arrows (xs.map Prod.snd) (.q k)) =
      arrows ((shrink b C xs).map Prod.snd) (.q (name b C k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := linked_heads (a x List.mem_cons_self)
    rw [List.map_cons,arrows_cons,thin,tagged_key h.2.2.2,← h.1,
      ih (fun _ m => a _ (List.mem_cons_of_mem _ m))]
    unfold shrink
    rw [List.filter_cons]
    by_cases e : result x.1 ∈ C <;> simp only [keep,e,decide_true,decide_false,
      if_true,if_false,Bool.false_eq_true,List.map_cons,arrows_cons] <;> rfl

/-- Every chosen marker witness survives with uniformly bounded width
    and tags. Both sides use exactly the same map at every occurrence. -/
theorem shrink_link (r : Rel (d+1) X Y) (m : result X ∈ C) (le : C.length ≤ w) :
    Short w (b+w) (d+1) (thin b C X) (thin b C Y) := by
  induction d generalizing X Y with
  | zero =>
    obtain ⟨k,n,rfl,rfl⟩ := link_row r
    rw [(row_shape k n).1] at m
    rw [thin_row]
    exact short_row (Nat.le_trans (slots_le C n) le)
      (Nat.lt_of_lt_of_le (name_small m) (Nat.add_le_add_left le _))
  | succ d ih =>
    cases r with
    | @next xs ys _ k a s p =>
      rw [final_tag] at m
      rw [thin_left a,thin_right (d := d) (fun x h => a _ (p.mem_iff.mp h))]
      apply Short.next _ (separated_filter s) ((p.filter _).map _)
        (Nat.le_trans (filter_size a s) le)
        (Nat.lt_of_lt_of_le (name_small m) (Nat.add_le_add_left le _))
      intro z e
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp e
      exact ih (a _ (kept h).1) (kept h).2

end HP.Fixed
