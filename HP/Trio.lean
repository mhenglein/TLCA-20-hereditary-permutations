import HP.Universal
import HP.Embed

/-! Three essential alternatives, including an arbitrarily deep marker.
    The same declaration contains a positive marker and negative tags. -/
namespace HP.Deep.Trio
open Tm Ty Decision Fixed Joint

def R := arr (p 0) (q 9)
def D := meet (arr top (q 0)) R
def W := arr top (arr top top)
def demands (d : Nat) := [W,p d,R]

theorem outside (d : Nat) : fits (D,p (d+1)) = false := by
  rfl

theorem three (d : Nat) : Covers (goals D (demands d)) := by
  apply goals_iff.mpr
  intro u g
  obtain ⟨m,ts,h,js,o,c⟩ := tree_iff.mp g 0
  have e := c.length_eq.symm.trans (o.length_eq.trans List.length_range)
  match m with
  | 0 =>
    cases List.eq_nil_of_length_eq_zero e
    exact ⟨R,by simp [demands],h.steps.typed.mpr (.snd (.var (i := 0) rfl))⟩
  | 1 =>
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp e
    refine ⟨p d,by simp [demands],h.steps.typed.mpr ?_⟩
    have a : Rel (d+1) (q 0) (q 0) :=
      .next (xs := []) (ys := []) (by simp) (by simp [Separate]) (.refl _)
    exact .perm a (.app (.fst (.var (i := 1) (A := D) rfl)) .top)
  | _+2 => exact ⟨W,by simp [demands],h.steps.typed.mpr (.lam (.lam .top))⟩

private theorem variable_part (v : Γ[i]? = some D) (h : Has Γ (var i) A)
    (e : B ∈ parts A) : B = arr top (q 0) ∨ B = R := by
  rcases origins h e with ⟨_,T,z,w,c⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
  cases Option.some.inj (w.symm.trans v)
  simpa [D,R,parts] using c

theorem need_R (d : Nat) : ¬ Covers (goals D [W,p d]) := by
  intro g
  have a : Real 0 (var 0) := ⟨0,0,rfl⟩
  obtain ⟨Y,e,h⟩ := goals_iff.mp g _ a.tree
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl <;>
    rcases variable_part rfl h List.mem_cons_self with q|q <;> cases q

theorem need_W (d : Nat) : ¬ Covers (goals D [p d,R]) := by
  intro g
  have a : Real 0 (cap 0 2) := ⟨2,1,2,_,_,Nat.le_refl _,.refl _,variables _ _ _,rfl⟩
  obtain ⟨Y,e,h⟩ := goals_iff.mp g _ a.tree
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · cases (cap_iff (X := D) (Y := p d) (n := 2) (by decide) (by simp [span])).mpr h
  · cases (cap_iff (X := D) (Y := R) (n := 2) (by decide) (by decide)).mpr h

private theorem unary_case (h : Has [B,D] (app (var 1) t) Y)
    (e : C ∈ parts Y) : C = q 0 ∨ (C = q 9 ∧ Has [B,D] t (p 0)) := by
  rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,X,T,z,b,a,c⟩|⟨_,z⟩ <;> cases z
  rcases variable_part rfl b List.mem_cons_self with r|r
  · cases r; exact .inl (List.mem_singleton.mp c)
  · cases r; exact .inr ⟨List.mem_singleton.mp c,a⟩

theorem need_marker : ¬ Covers (goals D [W,R]) := by
  intro g
  have a : Real 0 (branch 0 1 [cap 0 1]) :=
    ⟨1,2,1,[0],_,Nat.le_refl _,.refl _,.cons
      ⟨1,_,_,Nat.le_refl _,.refl _,variables _ _ _,rfl⟩ .nil,rfl⟩
  obtain ⟨Y,e,h⟩ := goals_iff.mp g _ a.tree
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · rcases unary_case (t := cap 0 1) (B := top) (Y := arr top top)
      (has_lam_arr h) List.mem_cons_self with q|⟨q,_⟩ <;> cases q
  · rcases unary_case (t := cap 0 1) (B := p 0) (Y := q 9)
      (has_lam_arr h) List.mem_cons_self with q|⟨_,f⟩
    · cases q
    · have z := Uniform.any_marker_limit (Γ := [p 0,D]) (i := 0) (X := p 0)
        (m := 0) (ts := [var 0]) rfl f
      exact Nat.not_succ_le_zero _ z

theorem encoded (d : Nat) : Family.Common (encode D (demands d)) :=
  encode_iff.mpr (three d)

end HP.Deep.Trio
