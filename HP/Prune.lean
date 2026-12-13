import HP.Decide

/-! Global thinning of the finite types that appear in a derivation.
    Level-one domains are protected by position from the right.
    Higher domains are protected by their final tag. -/
namespace HP.Fixed
open Ty Decision

def result : Ty → Nat
  | .q k => k
  | .arr _ Y => result Y
  | _ => 0

def arity : Ty → Nat
  | .arr _ Y => arity Y + 1
  | _ => 0

def key : Ty → Ty → Nat
  | .top, Y => arity Y
  | X, _ => result X

def locks : Ty → List Nat
  | .arr X Y => key X Y :: (locks X ++ locks Y)
  | .meet X Y => locks X ++ locks Y
  | _ => []

def bound : Ty → Nat
  | .q k => k+1
  | .arr X Y | .meet X Y => max (bound X) (bound Y)
  | _ => 0

/-- Reserve the tags below b. Give each protected new tag its position
    in C above b. Other tags stay disjoint from both sets. -/
def name (b : Nat) (C : List Nat) (k : Nat) : Nat :=
  if k < b then k else if k ∈ C then b + C.idxOf k else b + C.length + k

private theorem index_lt {C : List Nat} (h : k ∈ C) : C.idxOf k < C.length :=
  @List.idxOf_lt_length_of_mem Nat k _ instEquivBEqOfLawfulBEq C h

theorem name_small (h : k ∈ C) : name b C k < b + C.length := by
  unfold name
  rw [if_pos h]
  split
  · exact Nat.lt_of_lt_of_le (by assumption) (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left (index_lt h) _

theorem name_low (hi : i < b) (h : name b C i = name b C j) : i = j := by
  unfold name at h
  rw [if_pos hi] at h
  split at h
  · exact h
  · split at h
    · exact (Nat.not_le_of_gt hi (h.symm ▸ Nat.le_add_right _ _ : b ≤ i)).elim
    · exact (Nat.not_le_of_gt hi
        (h.symm ▸ Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..) : b ≤ i)).elim

theorem name_inj (b : Nat) (C : List Nat) {i j : Nat}
    (h : name b C i = name b C j) : i = j := by
  by_cases hi : i < b
  · exact name_low hi h
  by_cases hj : j < b
  · exact (name_low hj h.symm).symm
  have g (x : Nat) (a : ¬ x < b) (m : x ∉ C) : b+C.length ≤ name b C x := by
    rw [name,if_neg a,if_neg m]
    exact Nat.le_add_right ..
  by_cases mi : i ∈ C
  · by_cases mj : j ∈ C
    · unfold name at h
      rw [if_neg hi,if_neg hj,if_pos mi,if_pos mj] at h
      have eq := congrArg (fun n => C[n]?) (Nat.add_left_cancel h)
      rw [List.getElem?_eq_getElem (index_lt mi),
        List.getElem?_eq_getElem (index_lt mj),
        List.getElem_idxOf,List.getElem_idxOf] at eq
      exact Option.some.inj eq
    · exact (Nat.not_le_of_gt (name_small (b := b) mi) (h.symm ▸ g j hj mj)).elim
  · by_cases mj : j ∈ C
    · exact (Nat.not_le_of_gt (name_small (b := b) mj) (h ▸ g i hi mi)).elim
    unfold name at h
    rw [if_neg hi,if_neg hj,if_neg mi,if_neg mj] at h
    exact Nat.add_left_cancel h

def thin (b : Nat) (C : List Nat) : Ty → Ty
  | .top => .top
  | .q k => .q (name b C k)
  | .p d => .p d
  | .meet X Y => .meet (thin b C X) (thin b C Y)
  | .arr X Y =>
    if key X Y ∈ C then .arr (thin b C X) (thin b C Y) else thin b C Y

theorem thin_arr (m : key X Y ∈ C) :
    thin b C (.arr X Y) = .arr (thin b C X) (thin b C Y) := by
  rw [thin,if_pos m]

theorem fixed (s : locks A ⊆ C) (g : bound A ≤ b) : thin b C A = A := by
  induction A with
  | q k =>
    rw [bound] at g
    rw [thin,name,if_pos (show k < b by omega)]
  | meet X Y ih jh =>
    rw [bound] at g
    rw [thin,ih (fun _ m => s (List.mem_append_left _ m)) (by omega),
      jh (fun _ m => s (List.mem_append_right _ m)) (by omega)]
  | arr X Y ih jh =>
    rw [bound] at g
    rw [locks] at s
    obtain ⟨m,t⟩ := List.cons_subset.mp s
    rw [thin_arr m,ih (fun _ h => t (List.mem_append_left _ h)) (by omega),
      jh (fun _ h => t (List.mem_append_right _ h)) (by omega)]
  | _ => rfl

theorem thin_tags (h : j ∈ (thin b C X).tags) :
    ∃ k ∈ X.tags, name b C k = j := by
  induction X with
  | q k =>
    cases List.mem_singleton.mp h
    exact ⟨k,List.mem_cons_self,rfl⟩
  | meet X Y ih jh =>
    rw [thin,Ty.tags] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨k,m,e⟩ := ih h
      exact ⟨k,List.mem_append_left _ m,e⟩
    · obtain ⟨k,m,e⟩ := jh h
      exact ⟨k,List.mem_append_right _ m,e⟩
  | arr X Y ih jh =>
    rw [thin] at h
    split at h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨k,m,e⟩ := ih h
        exact ⟨k,List.mem_append_left _ m,e⟩
      · obtain ⟨k,m,e⟩ := jh h
        exact ⟨k,List.mem_append_right _ m,e⟩
    · obtain ⟨k,m,e⟩ := jh h
      exact ⟨k,List.mem_append_right _ m,e⟩
  | _ => cases h

def duo (b : Nat) (C : List Nat) (x : Link) : Link := (thin b C x.1,thin b C x.2)

theorem duo_tags (m : j ∈ tagsOf (duo b C x)) :
    ∃ k ∈ tagsOf x, name b C k = j := by
  rcases List.mem_append.mp m with h|h
  · obtain ⟨k,v,e⟩ := thin_tags (X := x.1) h
    exact ⟨k,List.mem_append_left _ v,e⟩
  · obtain ⟨k,v,e⟩ := thin_tags (X := x.2) h
    exact ⟨k,List.mem_append_right _ v,e⟩

theorem separate_duo (s : Separate k xs) :
    Separate (name b C k) (xs.map (duo b C)) := by
  constructor
  · intro y m h
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,g,e⟩ := duo_tags h
    cases name_inj b C e
    exact s.1 _ v g
  · apply List.pairwise_map.mpr
    apply s.2.imp
    intro x y p j h a
    obtain ⟨u,f,g⟩ := duo_tags h
    obtain ⟨v,t,w⟩ := duo_tags a
    cases name_inj b C (g.trans w.symm)
    exact p _ f t

theorem final_tag (xs : List Ty) (k : Nat) : result (arrows xs (.q k)) = k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem linked_heads (r : Rel (d+1) X Y) :
    result X = result Y ∧ result X ∈ X.tags ∧ X ≠ .top ∧ Y ≠ .top := by
  cases r with
  | @next xs ys _ k _ _ _ =>
    rw [final_tag,final_tag]
    refine ⟨rfl,result_mem _ _,?_,?_⟩
    · cases ys <;> intro e <;> cases e
    · cases xs <;> intro e <;> cases e

theorem tagged_key (v : X ≠ .top) : key X Y = result X := by
  cases X <;> first | rfl | contradiction

/-- A constructive length bound for distinct labels drawn from a list. -/
theorem distinct_bound {xs C : List Nat} (n : xs.Nodup) (s : xs ⊆ C) :
    xs.length ≤ C.length := by
  induction xs generalizing C with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,t⟩ := List.nodup_cons.mp n
    have p := Decision.take_label (s List.mem_cons_self)
    have g : xs ⊆ C.erase x := by
      intro j h
      exact (List.mem_cons.mp (p.mem_iff.mp (s (List.mem_cons_of_mem _ h)))).resolve_left
        (fun e => a (e ▸ h))
    rw [p.length_eq,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (ih t g)

end HP.Fixed
