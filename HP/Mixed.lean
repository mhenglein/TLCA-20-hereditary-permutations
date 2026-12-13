import HP.Positive
import HP.ArrowDepth

/-! Two declarations can cover all arities together while each fails alone. -/
namespace HP.Uniform
open Ty Tm Decision Family Fixed

def two (D : Ty) := Ty.arr D (.arr .top .top)

theorem together (d : Nat) :
    Common (.arr (.meet (two (.p d)) (two .top)) (two (.p d))) := by
  apply arbitrary_common
  apply arbitrary_of_test
  simp [two,parts,ignoreArgs,supply,consume,emptyDemand]

theorem alone (d : Nat) : ¬ Common (.arr (two (.p d)) (two (.p d))) := by
  intro all
  have g : TreeAt 1 2 0 (unary (unary (var 0))) :=
    ⟨1,[0],_,Nat.le_refl _,.refl _,
      .cons ⟨1,[0],[var 0],Nat.le_refl _,.refl _,.cons rfl .nil,rfl⟩ .nil,rfl⟩
  have h := has_lam_arr (has_lam_arr (all _ g.closed g.finite))
  have a := ArrowDepth.plain_app h rfl
    (X := .p d) (Y := .arr .top .top) (by rfl) .nil
  have l := any_marker_limit (Γ := [.p d,two (.p d)]) (X := .p d)
    (m := 0) (i := 0) (ts := [var 0]) (by rfl) a
  exact Nat.not_succ_le_zero _ l

theorem other (d : Nat) : ¬ Common (.arr (two .top) (two (.p d))) := by
  intro h
  have e := identity_iff.mpr (h identity (Nat.zero_lt_succ _) ⟨_,1,.refl,var_height _⟩)
  simp [two,supply,parts] at e

theorem mixed (d : Nat) :
    Common (.arr (.meet (two (.p d)) (two .top)) (two (.p d))) ∧
    ¬ Common (.arr (two (.p d)) (two (.p d))) ∧
    ¬ Common (.arr (two .top) (two (.p d))) :=
  ⟨together d,alone d,other d⟩

end HP.Uniform
