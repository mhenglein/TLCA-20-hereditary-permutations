import HP.Rebase

/-! All the ways a declaration can supply a prescribed result component
    after exactly n applications. Each route gives one entire row of demands. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

def extendRoute : List Ty × Ty → List (List Ty × Ty)
  | (ds,.arr A B) => (parts B).map fun C => (ds ++ [A], C)
  | _ => []

def routes (X : Ty) : Nat → List (List Ty × Ty)
  | 0 => (parts X).map fun A => ([],A)
  | n+1 => (routes X n).flatMap extendRoute

def rows (X : Ty) (n : Nat) (C : Ty) :=
  ((routes X n).filter fun r => r.2 == C).map Prod.fst

theorem row_mem : ds ∈ rows X n C ↔ (ds,C) ∈ routes X n := by
  simp only [rows,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,_⟩,⟨a,rfl⟩,rfl⟩
    exact a
  · exact fun a => ⟨_,⟨a,rfl⟩,rfl⟩

theorem route_zero : (ds,C) ∈ routes X 0 ↔ ds = [] ∧ C ∈ parts X := by
  rw [routes,List.mem_map]
  constructor
  · rintro ⟨_,e,h⟩
    cases h
    exact ⟨rfl,e⟩
  · rintro ⟨rfl,e⟩
    exact ⟨C,e,rfl⟩

theorem route_succ : (ds,C) ∈ routes X (n+1) ↔
    ∃ es A B, (es,Ty.arr A B) ∈ routes X n ∧ C ∈ parts B ∧ ds = es ++ [A] := by
  rw [routes,List.mem_flatMap]
  constructor
  · rintro ⟨⟨es,Y⟩,e,g⟩
    cases Y with
    | arr A B =>
      obtain ⟨D,p,h⟩ := List.mem_map.mp g
      cases h
      exact ⟨_,_,_,e,p,rfl⟩
    | _ => cases g
  · rintro ⟨es,A,B,e,g,rfl⟩
    exact ⟨_,e,List.mem_map.mpr ⟨C,g,rfl⟩⟩

theorem route_length (e : (ds,C) ∈ routes X n) : ds.length = n := by
  induction n generalizing ds C with
  | zero => rw [(route_zero.mp e).1]; rfl
  | succ n ih =>
    obtain ⟨es,A,B,h,_,rfl⟩ := route_succ.mp e
    simp [ih h]

theorem snoc_pair {R : α → β → Prop} {ys : List β}
    (c : PairwiseRel R xs (ys ++ [a])) :
    ∃ zs t, xs = zs ++ [t] ∧ PairwiseRel R zs ys ∧ R t a := by
  induction ys generalizing xs with
  | nil =>
    cases c with
    | cons h c =>
      cases c
      exact ⟨[],_,rfl,.nil,h⟩
  | cons y ys ih =>
    cases c with
    | cons h c =>
      obtain ⟨zs,t,rfl,p,g⟩ := ih c
      exact ⟨_::zs,t,rfl,.cons h p,g⟩

theorem take_route (v : Γ[i]? = some X)
    (r : (ds,C) ∈ routes X n) (c : PairwiseRel (Has Γ) ts ds) :
    Has Γ (apps (var i) ts) C := by
  induction n generalizing ds C ts with
  | zero =>
    obtain ⟨rfl,e⟩ := route_zero.mp r
    cases c
    exact part_typed (.var v) e
  | succ n ih =>
    obtain ⟨es,A,B,h,p,rfl⟩ := route_succ.mp r
    obtain ⟨zs,t,rfl,q,w⟩ := snoc_pair c
    rw [apps_single]
    exact part_typed (.app (ih h q) w) p

theorem find_route (v : Γ[i]? = some X)
    (h : Has Γ (apps (var i) ts) Y) (e : C ∈ parts Y) :
    ∃ ds ∈ rows X ts.length C, PairwiseRel (Has Γ) ts ds := by
  induction ts using snocInd generalizing Y C with
  | nil =>
    rcases origins h e with ⟨_,D,z,w,p⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    cases Option.some.inj (v.symm.trans w)
    exact ⟨[],row_mem.mpr (route_zero.mpr ⟨rfl,p⟩),.nil⟩
  | snoc ts t ih =>
    rw [apps_single] at h
    rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,A,B,z,g,b,p⟩|⟨_,z⟩ <;> cases z
    obtain ⟨ds,r,c⟩ := ih g List.mem_cons_self
    rw [List.length_append]
    exact ⟨ds ++ [A],row_mem.mpr (route_succ.mpr ⟨ds,A,B,row_mem.mp r,p,rfl⟩),c.snoc b⟩

theorem all_routes (v : Γ[i]? = some X) : Has Γ (apps (var i) ts) Y ↔
    ∀ C ∈ parts Y, ∃ ds ∈ rows X ts.length C, PairwiseRel (Has Γ) ts ds := by
  refine ⟨fun h _ e => find_route v h e,fun p => from_parts fun C e => ?_⟩
  obtain ⟨ds,r,c⟩ := p C e
  exact take_route v (row_mem.mp r) c

end HP.Joint
