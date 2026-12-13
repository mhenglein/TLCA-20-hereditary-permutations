import HP.Assemble

/-! Reduce universal coverage to all the neutral results met along
    the target's result arrows. There is no syntactic restriction here. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

/-- The old head has type X. ds records the declarations already peeled,
    most recent first. m is the number of lambdas still to be peeled. -/
def Every (X : Ty) (ds : List Ty) (Y : Ty) :=
  ∀ m (js : List Nat) ts, js.Perm (List.range (ds.length + m)) → PairwiseRel Real js ts →
    Has (ds ++ [X]) (branch ds.length m ts) Y

theorem lookup_last (ds : List Ty) (X : Ty) : (ds ++ [X])[ds.length]? = some X := by
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem real_vars (js : List Nat) : PairwiseRel Real js (js.map var) := by
  induction js with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨0,0,rfl⟩ ih

theorem Every.endless (g : Every X ds Y) : acceptsEndless Y = true := by
  let m := max (span X) (span Y) + 1
  let js := List.range (ds.length + m)
  have h := g m js _ (.refl _) (real_vars js)
  apply wide_end (lookup_last ds X) _ h
  · unfold m; omega
  · simp only [List.length_map,js,List.length_range,m]; omega

theorem Every.meet : Every X ds (.meet A B) ↔ Every X ds A ∧ Every X ds B :=
  ⟨fun h => ⟨fun m js ts p k => .fst (h m js ts p k),
    fun m js ts p k => .snd (h m js ts p k)⟩,
   fun h m js ts p k => .intro (h.1 m js ts p k) (h.2 m js ts p k)⟩

def AtHead (X : Ty) (ds : List Ty) (Y : Ty) :=
  ∀ js : List Nat, js.Perm (List.range ds.length) → ∀ ts, PairwiseRel Real js ts →
    Has (ds ++ [X]) (apps (var ds.length) ts) Y

theorem Every.arr : Every X ds (.arr A B) ↔ AtHead X ds (.arr A B) ∧ Every X (A::ds) B := by
  constructor
  · intro h
    refine ⟨fun js p ts k => h 0 js ts p k,?_⟩
    intro m js ts p k
    rw [List.length_cons,show ds.length+1+m=ds.length+(m+1) by omega] at p
    have b := has_lam_arr (h (m+1) js ts p k)
    unfold branch
    rw [List.length_cons,show ds.length+1+m=ds.length+(m+1) by omega]
    exact b
  · rintro ⟨a,b⟩ (_|m) js ts p k
    · exact a js p ts k
    · rw [show ds.length+(m+1)=(A::ds).length+m by rw [List.length_cons]; omega] at p
      have g := b m js ts p k
      unfold branch at *
      rw [List.length_cons,show ds.length+1+m=ds.length+(m+1) by omega] at g
      exact .lam g

theorem branch_tree {js : List Nat} (p : js.Perm (List.range m)) (c : PairwiseRel Real js ts) :
    Tree 0 (branch 0 m ts) := by
  apply tree_iff.mpr
  intro d
  refine ⟨m,ts,Family.heads _ _ _,js,p,c.mono ?_⟩
  intro i u g
  exact (tree_iff.mp g.tree d).down

theorem every_iff : Every X [] Y ↔ Common (.arr X Y) := by
  constructor
  · intro h t _ f
    obtain ⟨w,d,u,g,r⟩ := finite_normal f
    apply r.typed.mpr
    apply Has.lam
    cases d with
    | zero =>
      change u = var 0 at g
      subst u
      exact h 0 [] [] (.refl _) .nil
    | succ d =>
      obtain ⟨m,js,ts,_,p,c,rfl⟩ := g
      exact h m js ts (by simpa using p) (c.mono fun _ _ a => ⟨_,_,a⟩)
  · intro h m js ts p c
    have g := branch_tree (m := m) (by simpa using p) c
    exact has_lam_arr (Coverage.common_forces h
      (Coverage.through_all (t := lam _) ⟨_,.refl,g⟩ _))

def select (ds : List Ty) (js : List Nat) := js.map fun i => ds[i]?.getD .top

theorem assignment (X : Ty) (ds : List Ty) (l : ∀ j ∈ js, j < ds.length) :
    Assigned (ds ++ [X]) js (select ds js) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    have a := l _ List.mem_cons_self
    apply PairwiseRel.cons _ (ih (fun _ e => l _ (List.mem_cons_of_mem _ e)))
    simp [List.getElem?_append_left a,List.getElem?_eq_getElem a]

theorem neutral_iff : AtHead X ds (.arr A B) ↔
    ∀ js : List Nat, js.Perm (List.range ds.length) →
      RowCover sat ds.length (table (select ds js) (rows X ds.length (.arr A B))) := by
  apply forall_congr'
  intro js
  apply forall_congr'
  intro p
  have a := assignment X ds (js := js) fun _ e => List.mem_range.mp (p.mem_iff.mp e)
  have b := assemble (Y := .arr A B) (lookup_last ds X) a
  have e := a.length_eq.symm.trans (p.length_eq.trans List.length_range)
  rw [e] at b
  simpa only [parts,List.mem_singleton,forall_eq] using b

end HP.Joint
