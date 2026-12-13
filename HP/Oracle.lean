import HP.Root

/-! Each call along a single column uses one declaration. The result
    does not require an oracle for lists mixing several declarations. -/
namespace HP.Joint
open Tm Decision Uniform Fixed Family
variable {gate : Request → Bool}

abbrev Oracle := Ty → List Ty → Bool

def Valid (gate : Request → Bool) (q : Oracle) :=
  ∀ D ys, (goals D ys).all gate = true →
    (q D ys = true ↔ Covers (goals D ys))

def ask (q : Oracle) (xs : List Request) :=
  q ((xs.head?).map Prod.fst |>.getD .top) (xs.map Prod.snd)

theorem same_column {xs : List Request} (h : ∀ a ∈ xs, Prod.fst a = D) :
    goals (((xs : List Request).head?).map Prod.fst |>.getD .top) (xs.map Prod.snd) = xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have e : ((a::xs).head?.map Prod.fst |>.getD .top) = D := h a List.mem_cons_self
    rw [e,goals,List.map_map]
    apply List.map_congr_left (g := id) (by
      intro x k
      exact Prod.ext (h x k).symm rfl) |>.trans
    exact List.map_id _

def approved (gate : Request → Bool) (rs : List (List Request)) : Bool :=
  rs.all fun r => r.all gate

variable {q : Oracle}

theorem on_columns (o : Valid gate q) (h : approved gate rs = true)
    (l : ∀ r ∈ rs, r.map Prod.fst = ds) : InColumns sat (ask q) ds.length rs := by
  induction ds generalizing rs with
  | nil => trivial
  | cons D ds ih =>
    intro p k
    obtain ⟨a,b⟩ := split_parts_mem k
    constructor
    · apply ih
      · apply List.all_eq_true.mpr
        intro u e
        obtain ⟨r,m,x,rfl⟩ := mem_tails_iff.mp e
        exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (a _ m))).2
      · intro u e
        obtain ⟨r,m,x,rfl⟩ := mem_tails_iff.mp e
        exact (List.cons.inj (l _ (a _ m))).2
    · have f : ∀ x ∈ heads p.2, x.1 = D := by
        intro x e
        obtain ⟨r,m,u,rfl⟩ := mem_heads_iff.mp e
        exact (List.cons.inj (l _ (b _ m))).1
      have g : (heads p.2).all gate = true := by
        apply List.all_eq_true.mpr
        intro x e
        obtain ⟨r,m,u,rfl⟩ := mem_heads_iff.mp e
        exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (b _ m))).1
      have r := same_column f
      rw [sat_iff,ask,o _ _ (r.symm ▸ g),r]

theorem table_shape (l : RowsLength ds.length rs) :
    ∀ r ∈ table ds rs, r.map Prod.fst = ds := by
  intro r m
  obtain ⟨ys,e,rfl⟩ := List.mem_map.mp m
  have v := l _ e
  clear l e m
  induction ds generalizing ys with
  | nil => simp
  | cons D ds ih =>
    cases ys with
    | nil => cases v
    | cons Y ys => simp [ih ys (Nat.succ.inj v)]

theorem decide_table (o : Valid gate q) (l : RowsLength ds.length rs)
    (h : approved gate (table ds rs) = true) :
    boxes (ask q) (table ds rs) ds.length = true ↔ RowCover sat ds.length (table ds rs) :=
  boxes_local sat _ _ _ (table_length l) (on_columns o h (table_shape l))

abbrev Allowed := {a : Request // fits a = true}
def satQ (t : Child) (a : Allowed) := sat t a.val
instance satQDecidable : DecidableRel satQ := fun t a => satDecidable t a.val

theorem exact_sat : ExactCover satQ (fun xs => covers (xs.map Subtype.val)) := by
  intro xs
  have s : (xs.map Subtype.val).all fits = true := by
    rw [List.all_eq_true]
    intro a m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact x.property
  rw [covers_iff s,← sat_iff]
  simp [satQ]

def decideRows (rs : List (List Allowed)) (n : Nat) (l : RowsLength n rs) :
    Decidable (RowCover satQ n rs) :=
  decidable_of_iff (_ = true) (boxes_iff _ _ exact_sat _ _ l)

end HP.Joint
