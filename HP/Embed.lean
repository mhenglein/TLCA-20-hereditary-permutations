import HP.Rebase

/-! Encode a finite disjunction of child judgments as one common type.

    The head declaration has one component for the old declaration `D`, and
    one component for each requested result.  A unary node therefore chooses
    either the old declaration or one of the requested results.  The former
    is harmless when `D` itself supplies a requested result.
-/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

def allTwo : List Ty → Ty
  | [] => .top
  | Y :: ys => .meet (two Y) (allTwo ys)

@[simp] theorem parts_allTwo : parts (allTwo ys) = ys.map two := by
  induction ys with
  | nil => rfl
  | cons Y ys ih => simp [allTwo, parts, two, ih]

def supplied (D : Ty) (ys : List Ty) : Bool :=
  ys.any (fun Y => supply (parts D) Y)

theorem supplied_iff : supplied D ys = true ↔
    ∃ Y ∈ ys, supply (parts D) Y = true := by
  unfold supplied
  rw [List.any_eq_true]

def head (D : Ty) (ys : List Ty) : Ty :=
  .meet (two D) (allTwo ys)

def encode (D : Ty) (ys : List Ty) : Ty :=
  if supplied D ys then .arr (head D ys) (two D) else .q 0

theorem head_parts (h : A ∈ parts (head D ys)) :
    A = two D ∨ ∃ Y ∈ ys, A = two Y := by
  change A ∈ parts (two D) ++ parts (allTwo ys) at h
  rw [parts_allTwo] at h
  rcases List.mem_append.mp h with h|h
  · left
    have q : A = two D := by simpa [parts,two] using h
    exact q
  · right
    obtain ⟨Y,m,rfl⟩ := List.mem_map.mp h
    exact ⟨Y,m,rfl⟩

theorem head_mem (m : Y ∈ ys) : two Y ∈ parts (head D ys) := by
  change two Y ∈ parts (two D) ++ parts (allTwo ys)
  rw [parts_allTwo]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨Y,m,rfl⟩)

theorem var_supply (h : Has [D] (.var 0) Y) :
    supply (parts D) Y = true := by
  simp only [supply,List.all_eq_true,List.contains_iff_mem]
  intro B m
  rcases origins h m with ⟨_,X,e,v,a⟩|⟨_,_,_,_,e,_,_,_⟩|⟨_,e⟩
  · cases e
    have q : D = X := by simpa using v
    cases q
    exact a
  · cases e
  · cases e

theorem derive (s : supply (parts D) Y = true) (h : Has Γ t D) :
    Has Γ t Y := by
  apply from_parts
  intro B m
  have all : ∀ C ∈ parts Y, C ∈ parts D := by
    simpa only [supply,List.all_eq_true,List.contains_iff_mem] using s
  exact part_typed h (all B m)

theorem child_finite (c : Child) :
    Closed (lam (branch 0 1 [c.val])) ∧
      FiniteHP (lam (branch 0 1 [c.val])) := by
  obtain ⟨w,d,g⟩ := c.property
  have v := g.valid
  have p : PairwiseRel
      (fun j u => Height (d+1) j u ∧ ∀ k, j < k → Scoped k u)
      [0] [c.val] := .cons ⟨v.1,v.2⟩ .nil
  have b := branch_valid (i := 0) (n := d) (m := 1)
    (us := [c.val]) (.refl _) p
  exact ⟨b.2 1 (by decide),⟨_,_,.refl,b.1⟩⟩

theorem lift_child (s : Scoped 1 u) (h : Has [D] u Y) :
    Has [D,head D ys] u Y := by
  have p : SameAt [D] u [D,head D ys] u := same_scoped s (fun j e => by
    cases j with
    | zero => rfl
    | succ j => omega)
  exact p.typed.mp h

theorem lower_child (s : Scoped 1 u) (h : Has [D,head D ys] u Y) :
    Has [D] u Y := by
  have p : SameAt [D] u [D,head D ys] u := same_scoped s (fun j e => by
    cases j with
    | zero => rfl
    | succ j => omega)
  exact p.typed.mpr h

theorem common_of_covers (hs : supplied D ys = true)
    (h : Covers (goals D ys)) : Common (encode D ys) := by
  intro t c f
  obtain ⟨w,k,u,g,r⟩ := finite_normal f
  have q : Has [] (lam u) (encode D ys) := by
    simp [encode,hs]
    apply Has.lam
    cases k with
    | zero =>
      change u = var 0 at g
      subst u
      exact .fst (.var rfl)
    | succ k =>
      obtain ⟨m,xs,us,_,p,v,rfl⟩ := g
      match m with
      | 0 =>
        have z := v.length_eq.symm.trans (p.length_eq.trans List.length_range)
        cases List.eq_nil_of_length_eq_zero z
        exact .fst (.var rfl)
      | 1 =>
        cases singleton_labels p
        cases us with
        | nil => cases v
        | cons a us =>
          cases us with
          | nil =>
            cases v with
            | cons av q =>
              cases q
              obtain ⟨Y,mY,hy⟩ :=
                (goals_iff.mp h) a (Real.tree ⟨w,k,av⟩)
              apply Has.lam
              have hf : Has [D,head D ys] (var 1) (two Y) :=
                part_typed (.var rfl) (head_mem mY)
              have ha : Has [D,head D ys] a Y :=
                lift_child (s := av.valid.2 1 (by decide)) hy
              simpa [apps,two,lams] using (Has.app hf ha)
          | cons b bs =>
            have z := v.length_eq.symm.trans (p.length_eq.trans List.length_range)
            cases Nat.succ.inj z
      | _+2 => exact .lam (.lam .top)
  exact (r.typed.mpr q)

theorem covers_of_common (hs : supplied D ys = true)
    (h : Common (encode D ys)) : Covers (goals D ys) := by
  apply sat_iff.mp
  intro c
  obtain ⟨w,k,g⟩ := c.property
  have cf : Closed (lam (branch 0 1 [c.val])) ∧
      FiniteHP (lam (branch 0 1 [c.val])) := child_finite c
  have hh := h _ cf.1 cf.2
  simp [encode,hs] at hh
  have hb := has_lam_arr hh
  have hb' := has_lam_arr hb
  have hb'' : Has [D,head D ys] (app (var 1) c.val)
      (.arr .top .top) := by simpa [branch,apps,lams] using hb'
  rcases origins (B := .arr .top .top) hb'' (by simp [parts]) with
    ⟨_,_,e,_,_⟩|⟨f,a,X,Y,e,hf,ha,_⟩|⟨_,e⟩
  · cases e
  · cases e
    have hf' : .arr X Y ∈ parts (head D ys) := by
      rcases origins (B := .arr X Y) hf (by simp [parts]) with
        ⟨_,Z,e',v',m⟩|⟨_,_,_,_,e',_,_,_⟩|⟨_,e'⟩
      · cases e'
        have q : head D ys = Z := by simpa using v'
        cases q
        exact m
      · cases e'
      · cases e'
    rcases head_parts hf' with eD|⟨Z,mZ,eY⟩
    ·
      have eD' : X = D ∧ Y = .arr .top .top := by
        simpa [two] using Ty.arr.inj eD
      rcases eD' with ⟨rfl,rfl⟩
      obtain ⟨Z,mZ,sZ⟩ := supplied_iff.mp hs
      refine ⟨_,List.mem_map.mpr ⟨Z,mZ,rfl⟩,?_⟩
      exact derive sZ (lower_child (g.valid.2 1 (by decide)) ha)
    ·
      have eY' : X = Z ∧ Y = .arr .top .top := by
        simpa [two] using Ty.arr.inj eY
      have haZ : Has [D,head D ys] c.val Z := by
        rw [← eY'.1]
        exact ha
      refine ⟨(D,Z),List.mem_map.mpr ⟨Z,mZ,rfl⟩,?_⟩
      exact lower_child (g.valid.2 1 (by decide)) haZ
  · cases e

theorem not_common_q : ¬ Common (.q 0) := by
  intro h
  have q := h (lam (var 0)) (by simp [Closed,Scoped])
    ⟨_,1,.refl,var_height 0⟩
  exact has_lam_q q

theorem no_covers_unsupplied (hs : supplied D ys ≠ true) :
    ¬ Covers (goals D ys) := by
  intro h
  obtain ⟨Y,mY,hy⟩ := (goals_iff.mp h) (var 0)
    (Real.tree ⟨0,0,rfl⟩)
  exact hs (supplied_iff.mpr ⟨Y,mY,var_supply hy⟩)

theorem encode_iff : Common (encode D ys) ↔ Covers (goals D ys) := by
  by_cases hs : supplied D ys = true
  · exact ⟨covers_of_common hs,common_of_covers hs⟩
  · constructor
    · intro h
      exfalso
      apply not_common_q
      simpa [encode,hs] using h
    · intro h
      exfalso
      exact no_covers_unsupplied hs h

end HP.Joint
