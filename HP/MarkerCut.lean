import HP.Universal

/-! Varying marker indices. A witness can be cut at a common depth on
both sides, even when its two argument orders differ. -/
namespace HP.Marker
open Ty Decision

def rename (f : Nat → Nat) : Ty → Ty
  | .top => .top
  | .q k => .q k
  | .p j => .p (f j)
  | .meet X Y => .meet (rename f X) (rename f Y)
  | .arr X Y => .arr (rename f X) (rename f Y)

theorem span_rename (f : Nat → Nat) (A : Ty) : span (rename f A) = span A := by
  induction A <;> simp_all [rename,span]

/-- Count domain steps. At the boundary retain the terminal tag. -/
def trim (n : Nat) : Ty → Ty
  | .arr X Y => match n with
    | 0 => trim 0 Y
    | m+1 => .arr (trim m X) (trim (m+1) Y)
  | .meet X Y => .meet (trim n X) (trim n Y)
  | A => A

theorem trim_zero (ds : List Ty) (k : Nat) : trim 0 (arrows ds (.q k)) = .q k := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => rw [arrows_cons,trim,ih]

theorem trim_succ (n : Nat) (ds : List Ty) (k : Nat) :
    trim (n+1) (arrows ds (.q k)) = arrows (ds.map (trim n)) (.q k) := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => rw [arrows_cons,trim,ih,List.map_cons,arrows_cons]

theorem trim_tags (n : Nat) (X : Ty) : (trim n X).tags ⊆ X.tags := by
  induction X generalizing n with
  | arr X Y x y =>
    cases n with
    | zero => exact fun _ h => List.mem_append_right _ (y 0 h)
    | succ n =>
      rw [trim,Ty.tags,Ty.tags]
      intro j h
      exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun t => x n t) (fun t => y (n+1) t))
  | meet X Y x y =>
    rw [trim,Ty.tags,Ty.tags]
    intro j h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun t => x n t) (fun t => y n t))
  | _ => exact List.Subset.refl _

def cutPair (n : Nat) (z : Link) : Link := (trim n z.1, trim n z.2)

theorem trim_separate (s : Separate k xs) (n : Nat) :
    Separate k (xs.map (cutPair n)) := by
  have sub (x : Link) : tagsOf (cutPair n x) ⊆ tagsOf x := by
    intro j h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun t => trim_tags n x.1 t)
      (fun t => trim_tags n x.2 t))
  constructor
  · intro z h
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp h
    exact fun u => s.1 x e (sub x u)
  · apply List.pairwise_map.mpr
    exact s.2.imp fun {x y} h j a b => h j (sub x a) (sub y b)

/-- A relation may change depth above the cut. Below it the indices agree. -/
theorem trim_link (r : Rel d X Y) (a : d = e ∨ (n < d ∧ n < e)) :
    Rel e (trim n X) (trim n Y) := by
  induction r generalizing n e with
  | zero =>
    have : e = 0 := (a.resolve_right fun h => Nat.not_lt_zero _ h.1).symm
    subst e
    exact .zero
  | @next xs ys d k _ s p ih =>
    cases e with
    | zero => exact (a.elim (fun h => Nat.noConfusion h) (fun h => (Nat.not_lt_zero _ h.2).elim))
    | succ e =>
      cases n with
      | zero =>
        rw [trim_zero,trim_zero]
        exact .next (xs := []) (ys := []) (by simp) (by simp [Separate]) (.refl _)
      | succ n =>
        have b : ∀ z ∈ xs.map (cutPair n), Rel e z.1 z.2 := by
          intro z h
          obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
          exact ih x m (n := n) (a.imp Nat.succ.inj fun t =>
            ⟨Nat.lt_of_succ_lt_succ t.1,Nat.lt_of_succ_lt_succ t.2⟩)
        rw [trim_succ,trim_succ]
        simpa only [List.map_map,Function.comp_def,cutPair] using
          Rel.next b (trim_separate s n) (p.map (cutPair n))

theorem trim_small (b : span X ≤ n) : trim n X = X := by
  induction X generalizing n with
  | arr X Y x y =>
    rw [span] at b
    cases n with
    | zero => omega
    | succ n => rw [trim,x (by omega),y (by omega)]
  | meet X Y x y =>
    rw [span] at b
    rw [trim,x (by omega),y (by omega)]
  | _ => rfl

theorem trim_row (n k r : Nat) : trim (n+1) (row k r) = row k r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [row,trim,ih]; rfl

theorem plain_rename (p : Joint.Plain X) (f : Nat → Nat) : rename f X = X := by
  induction p with
  | arrow _ _ _ x y => rw [rename,x,y]
  | _ => rfl

/-- Marker indices are zero-based. No injectivity is required. -/
def Above (n : Nat) (f : Nat → Nat) := ∀ j, f j = j ∨ (n ≤ j ∧ n ≤ f j)

theorem Above.down (a : Above n f) (b : m ≤ n) : Above m f :=
  fun j => (a j).imp_right fun h => ⟨Nat.le_trans b h.1,Nat.le_trans b h.2⟩

theorem Above.link (a : Above n f) (r : Rel (j+1) X Y) :
    Rel (f j + 1) (trim n X) (trim n Y) := by
  exact trim_link r ((a j).imp (fun e => congrArg Nat.succ e.symm)
    fun h => ⟨Nat.lt_succ_of_le h.1,Nat.lt_succ_of_le h.2⟩)

/-- Use the same map for ordinary types and the two sides of a witness. -/
def change (f : Nat → Nat) (n : Nat) (X : Ty) := trim n (rename f X)

theorem change_small (b : span X ≤ n) : change f n X = rename f X :=
  trim_small (by rwa [span_rename])

theorem change_arr : change f (n+1) (.arr X Y) =
    .arr (change f n X) (change f (n+1) Y) := rfl

theorem Above.change_link (a : Above n f) (r : Rel (j+1) X Y) :
    Rel (f j + 1) (change f n X) (change f n Y) := by
  obtain ⟨x,y⟩ := Joint.plain_link r
  rw [change,change,plain_rename x,plain_rename y]
  exact a.link r

/-- At depth zero a whole arrow component can disappear. Work on
judgments of the original components instead of equating their lists. -/
theorem change_parts : Has Γ t (change f n X) ↔
    ∀ A ∈ parts X, Has Γ t (change f n A) := by
  induction X with
  | top => exact ⟨fun _ _ h => (by cases h),fun _ => .top⟩
  | meet X Y x y =>
    constructor
    · intro a B e
      exact (List.mem_append.mp e).elim (x.mp (.fst a) _) (y.mp (.snd a) _)
    · intro a
      exact .intro (x.mpr (fun _ b => a _ (List.mem_append_left _ b)))
        (y.mpr (fun _ b => a _ (List.mem_append_right _ b)))
  | _ => exact ⟨fun a _ e => by cases List.mem_singleton.mp e; exact a,
      fun h => h _ List.mem_cons_self⟩

end HP.Marker
