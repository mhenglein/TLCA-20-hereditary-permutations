import HP.Mixed

/-! The example left as a hand proof in the preceding paper. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

def choice (d : Nat) := Ty.arr (.meet (two (.p d)) (two (.arr .top .top))) (two (.p d))

theorem leaf_or_lambda (a : TreeAt w k i u) :
    u = var i ∨ ∃ t, u = lam t := by
  cases k with
  | zero => exact .inl a
  | succ k =>
    obtain ⟨m,xs,us,_,p,c,rfl⟩ := a
    cases m with
    | zero =>
      have z := c.length_eq.symm.trans (p.length_eq.trans List.length_range)
      cases List.eq_nil_of_length_eq_zero z
      exact .inl rfl
    | succ => exact .inr ⟨_,rfl⟩

theorem by_shape (d : Nat) : Common (choice d) := by
  intro t _ f
  obtain ⟨w,k,u,g,r⟩ := finite_normal f
  apply r.typed.mpr
  apply Has.lam
  cases k with
  | zero =>
    change u = var 0 at g
    subst u
    exact .fst (.var rfl)
  | succ k =>
    obtain ⟨m,xs,us,_,p,c,rfl⟩ := g
    match m with
    | 0 =>
      have z := c.length_eq.symm.trans (p.length_eq.trans List.length_range)
      cases List.eq_nil_of_length_eq_zero z
      exact .fst (.var rfl)
    | 1 =>
      cases singleton_labels p
      cases c with
      | cons a q =>
        cases q
        apply Has.lam
        rcases leaf_or_lambda a with e|⟨b,e⟩ <;> subst_vars
        · exact .app (.fst (.var (i := 1) rfl)) (.var (i := 0) rfl)
        · exact .app (.snd (.var (i := 1) rfl)) (.lam .top)
    | _+2 => exact .lam (.lam .top)

theorem worked : ∀ t, Closed t → Hereditary t → Has [] t (choice 1) :=
  Coverage.common_iff.mp (by_shape 1)

end HP.Joint
