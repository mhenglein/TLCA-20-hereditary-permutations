import HP.Unify
import HP.Meaning

/-! A hint specifies one end of a link up to tag names. Each unknown
    domain receives a separate search, sharing the same final constraints. -/
namespace HP.Constraint
open Decision

abbrev Hint := Option Ty
abbrev Pattern := List Hint

def erase (A : Ty) := val (fun _ => 0) A

def Matches : Hint → Ty → Prop
  | none, _ => True
  | some A, B => erase A = erase B

def Align (ps : Pattern) (xs : List Link) :=
  PairwiseRel (fun p (x : Link) => Matches p x.1) ps xs

def skeleton : Ty → List Pattern
  | .q _ => [[]]
  | .arr X Y => (skeleton Y).map (List.cons (some X))
  | _ => []

def blank (w : Nat) : List Pattern :=
  (List.range (w+1)).map (fun r => List.replicate r none)

def layouts (w : Nat) : Hint → List Pattern
  | none => blank w
  | some A => skeleton A

theorem erase_val (ρ : Env) (A : Ty) : erase (val ρ A) = erase A := by
  unfold erase
  induction A <;> simp_all [val]

theorem blank_ok (xs : List Link) (l : xs.length ≤ w) :
    ∃ ps ∈ blank w, Align ps xs := by
  refine ⟨_,List.mem_map.mpr ⟨xs.length,List.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩,?_⟩
  clear l
  induction xs with
  | nil => exact .nil
  | cons x xs ih => rw [List.length_cons,List.replicate_succ]; exact .cons trivial ih

theorem skeleton_ok (A : Ty) (xs : List Link) (i : Nat) :
    (∃ ps ∈ skeleton A, Align ps xs) ↔ erase A = erase (arrows (xs.map Prod.fst) (.q i)) := by
  induction A generalizing xs with
  | arr B A _ ih =>
    cases xs with
    | nil =>
      constructor
      · rintro ⟨ps,g,h⟩
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
        cases h
      · intro e; cases e
    | cons x xs =>
      rw [List.map_cons,arrows_cons]
      have eq : erase (.arr B A) = erase (.arr x.1 (arrows (xs.map Prod.fst) (.q i))) ↔
          Matches (some B) x.1 ∧ erase A = erase (arrows (xs.map Prod.fst) (.q i)) :=
        Ty.arr.injEq .. |>.to_iff
      rw [eq,← ih]
      constructor
      · rintro ⟨ps,g,h⟩
        obtain ⟨ps,u,rfl⟩ := List.mem_map.mp g
        cases h with | cons a b => exact ⟨a,ps,u,b⟩
      · rintro ⟨a,ps,u,b⟩
        exact ⟨_,List.mem_map.mpr ⟨ps,u,rfl⟩,.cons a b⟩
  | q =>
    cases xs with
    | nil => exact iff_of_true ⟨[],List.mem_cons_self,.nil⟩ rfl
    | cons x xs =>
      constructor
      · rintro ⟨ps,h,a⟩
        cases List.mem_singleton.mp h
        cases a
      · intro e; cases e
  | top | p | meet =>
    cases xs <;> simp [skeleton,erase,arrows,val]

theorem layouts_ok (z : Hint) (l : xs.length ≤ w) (i : Nat) :
    (∃ ps ∈ layouts w z, Align ps xs) ↔ Matches z (arrows (xs.map Prod.fst) (.q i)) := by
  cases z with
  | none => exact iff_of_true (blank_ok xs l) trivial
  | some A => exact skeleton_ok A xs i

/-- The specification quantifies over all uses of a symbolic pair.
    Such a use may constrain old names as well as names the pair introduces. -/
def Produces (f : Pick Link) (P : Link → Prop) :=
  ∀ n (k : Link → Job) (q : Link → Env → Prop), (∀ x, Stable n (q x)) →
    (∀ m, n ≤ m → ∀ x, Ready m x → Spec m (k x) (fun ρ => q (pair ρ x) ρ)) →
    Spec n (f k) (fun ρ => ∃ x, P x ∧ q x ρ)

def Conforms (w d : Nat) (z : Hint) (x : Link) :=
  Shape w d x.1 x.2 ∧ Matches z x.2

def collect (gen : Hint → Pick Link) : Pattern → Pick (List Link)
  | [], k => k []
  | p::ps, k => gen p fun x => collect gen ps fun xs => k (x.swap::xs)

def FamilyOf (w d : Nat) (ps : Pattern) (xs : List Link) :=
  (∀ x ∈ xs, Shape w d x.1 x.2) ∧ Align ps xs

theorem family_cons : FamilyOf w d (p::ps) xs ↔
    ∃ x, Conforms w d p x ∧ ∃ ys, FamilyOf w d ps ys ∧ xs = x.swap::ys := by
  constructor
  · rintro ⟨a,e⟩
    cases e with
    | @cons _ x _ ys h t =>
      exact ⟨x.swap,⟨(a _ List.mem_cons_self).symm,h⟩,ys,
        ⟨fun _ m => a _ (List.mem_cons_of_mem _ m),t⟩,rfl⟩
  · rintro ⟨x,⟨h,m⟩,ys,⟨a,p⟩,rfl⟩
    exact ⟨List.forall_mem_cons.mpr ⟨h.symm,a⟩,.cons m p⟩

theorem collect_spec {gen : Hint → Pick Link}
    (ih : ∀ z, Produces (gen z) (Conforms w d z))
    (ps : Pattern) (n : Nat) (k : List Link → Job) (q : List Link → Env → Prop)
    (g : ∀ xs, Stable n (q xs))
    (e : ∀ m, n ≤ m → ∀ xs : List Link, (∀ x ∈ xs, Ready m x) →
      Spec m (k xs) (fun ρ => q (xs.map (pair ρ)) ρ)) :
    Spec n (collect gen ps k) (fun ρ => ∃ xs, FamilyOf w d ps xs ∧ q xs ρ) := by
  induction ps generalizing n k q with
  | nil =>
    rw [collect]
    apply (e n (Nat.le_refl _) [] (by simp)).change
    intro ρ
    constructor
    · intro h; exact ⟨[],⟨by simp,.nil⟩,h⟩
    · rintro ⟨xs,⟨_,t⟩,h⟩; cases t; exact h
  | cons p ps rec =>
    rw [collect]
    let Q := fun x : Link => fun ρ : Env => ∃ ys, FamilyOf w d ps ys ∧ q (x.swap::ys) ρ
    have a : ∀ x, Stable n (Q x) := by
      intro x ρ σ l
      exact exists_congr fun ys => and_congr Iff.rfl (g _ _ _ l)
    refine (ih p n _ Q a ?_).change ?_
    · intro m l x u
      refine rec m _ (fun ys ρ => q ((pair ρ x).swap::ys) ρ) ?_ ?_
      · intro ys ρ σ b
        dsimp
        rw [agree_pair b u]
        exact g _ ρ σ (b.down l)
      intro r h ys v
      exact e r (Nat.le_trans l h) (x.swap::ys) (List.forall_mem_cons.mpr
        ⟨⟨u.2.up h,u.1.up h⟩,v⟩)
    intro ρ
    constructor
    · rintro ⟨x,h,ys,t,c⟩
      exact ⟨_,family_cons.mpr ⟨x,h,ys,t,rfl⟩,c⟩
    · rintro ⟨xs,h,c⟩
      obtain ⟨x,u,ys,t,rfl⟩ := family_cons.mp h
      exact ⟨x,u,ys,t,c⟩

end HP.Constraint
