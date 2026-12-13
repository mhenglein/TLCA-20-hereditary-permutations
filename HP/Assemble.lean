import HP.Routes
import HP.Boxes

/-! Reindex each child independently. A row still comes from one route
    for the entire spine, and uses the given binder permutation throughout. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

def table (ds : List Ty) (rs : List (List Ty)) : List (List Request) :=
  rs.map (List.zip ds)

inductive Moves (Γ : List Ty) : List Ty → List Tm → List Child → Prop where
  | nil : Moves Γ [] [] []
  | cons {u : Child} : SameAt Γ t [D] u.val → Moves Γ ds ts us →
      Moves Γ (D::ds) (t::ts) (u::us)

theorem Moves.zip (p : Moves Γ ds ts us) (e : ys.length = ds.length) :
    PairwiseRel (Has Γ) ts ys ↔ PairwiseRel sat us (ds.zip ys) := by
  induction p generalizing ys with
  | nil =>
    cases List.eq_nil_of_length_eq_zero e
    exact iff_of_true .nil .nil
  | cons a _ ih =>
    cases ys with
    | nil => cases e
    | cons Y ys =>
      have b := ih (Nat.succ.inj e)
      constructor
      · intro h
        cases h with | cons v r => exact .cons (a.move v) (b.mp r)
      · intro h
        cases h with | cons v r => exact .cons (a.symm.move v) (b.mpr r)

theorem Moves.choose (p : Moves Γ ds ts us) (l : RowsLength ds.length rs) :
    (∃ ys ∈ rs, PairwiseRel (Has Γ) ts ys) ↔
    ∃ r ∈ table ds rs, PairwiseRel sat us r := by
  constructor
  · rintro ⟨ys,m,v⟩
    exact ⟨_,List.mem_map.mpr ⟨ys,m,rfl⟩,(p.zip (l _ m)).mp v⟩
  · rintro ⟨r,e,v⟩
    obtain ⟨ys,m,rfl⟩ := List.mem_map.mp e
    exact ⟨ys,m,(p.zip (l _ m)).mpr v⟩

abbrev Assigned (Γ : List Ty) := PairwiseRel (fun (j : Nat) (D : Ty) => Γ[j]? = some D)

theorem realize (a : Assigned Γ js ds) (u : List Child) (e : u.length = ds.length) :
    ∃ ts, PairwiseRel Real js ts ∧ Moves Γ ds ts u := by
  induction a generalizing u with
  | nil =>
    cases List.eq_nil_of_length_eq_zero e
    exact ⟨[],.nil,.nil⟩
  | @cons i D _ _ v _ ih =>
    cases u with
    | nil => cases e
    | cons t us =>
      obtain ⟨s,b,f⟩ := relabel t.property i
      obtain ⟨ts,c,h⟩ := ih us (Nat.succ.inj e)
      exact ⟨s::ts,.cons b c,.cons (f [D] Γ v.symm).symm h⟩

theorem extract (a : Assigned Γ js ds) (c : PairwiseRel Real js ts) :
    ∃ us, us.length = ds.length ∧ Moves Γ ds ts us := by
  induction a generalizing ts with
  | nil =>
    cases c
    exact ⟨[],rfl,.nil⟩
  | @cons i D _ _ v _ ih =>
    cases c with
    | cons h k =>
      obtain ⟨u,b,f⟩ := relabel h 0
      obtain ⟨us,e,r⟩ := ih k
      exact ⟨⟨u,b⟩::us,congrArg Nat.succ e,.cons (f Γ [D] v) r⟩

theorem rows_length : RowsLength n (rows X n C) :=
  fun _ e => route_length (row_mem.mp e)

theorem table_length (l : RowsLength ds.length rs) :
    RowsLength ds.length (table ds rs) := by
  intro r k
  obtain ⟨ys,m,rfl⟩ := List.mem_map.mp k
  simp [l _ m]

theorem assemble (v : Γ[i]? = some X) (a : Assigned Γ js ds) :
    (∀ ts, PairwiseRel Real js ts → Has Γ (apps (var i) ts) Y) ↔
    ∀ C ∈ parts Y, RowCover sat ds.length (table ds (rows X ds.length C)) := by
  constructor
  · intro h C e us l
    obtain ⟨ts,c,p⟩ := realize a us l
    have g := find_route v (h _ c) e
    rw [c.length_eq.symm,a.length_eq] at g
    exact (p.choose rows_length).mp g
  · intro h ts c
    obtain ⟨us,e,p⟩ := extract a c
    apply (all_routes v).mpr
    intro C k
    rw [c.length_eq.symm,a.length_eq]
    exact (p.choose rows_length).mpr (h C k us e)

end HP.Joint
