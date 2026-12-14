import HP.Matching

/-! The first two samples of an arrow scan are its cap and the identity.
    Use structural tests for these, in order, before generating any trees.
    If the codomain admits every lambda, no further sample is needed. -/
namespace HP.Quick
open Tm Decision

def counterexample : Ty → Option Tm
  | .arr X Y =>
    if acceptsEndless Y then
      if supply (parts X) Y then
        if acceptsLambda Y then none else Matching.counterexample (.arr X Y)
      else some identity
    else some (lam (cap 0 (span (.arr X Y))))
  | A => Matching.counterexample A

def viaChildren : Ty → Bool
  | .arr X Y => acceptsEndless Y && supply (parts X) Y &&
      (acceptsLambda Y || Matching.viaChildren (.arr X Y))
  | A => Matching.viaChildren A

private theorem cap_check (X Y : Ty) :
    Matching.checkRoot (.arr X Y) (cap 0 (max (span X) (span Y) + 1)) =
      acceptsEndless Y := by
  rw [Matching.checkRoot,span,if_pos rfl]
  rfl

theorem cap_first (X : Ty) (e : acceptsEndless Y = false) :
    Matching.counterexample (.arr X Y) = some (lam (cap 0 (span (.arr X Y)))) := by
  rw [Matching.counterexample,span,Deep.scan,Nat.add_zero,cap_check,e]
  rfl

theorem identity_second (e : acceptsEndless Y = true) (a : supply (parts X) Y = false) :
    Matching.counterexample (.arr X Y) = some identity := by
  have v : Matching.checkRoot (.arr X Y) (var 0) = false := by
    have z : var 0 ≠ cap 0 (span (.arr X Y)) := by
      rw [span,cap,branch,lams]; intro h; cases h
    rw [Matching.checkRoot,if_neg z]
    have b : Matching.test identity (.arr X Y) = supply (parts X) Y :=
      Bool.eq_iff_iff.mpr ((Matching.test_iff (t := identity) trivial).trans identity_iff.symm)
    exact b.trans a
  rw [Matching.counterexample,span,Deep.scan,Nat.add_zero,cap_check,e,List.range_succ_eq_map]
  simp only [List.findSome?_cons,orders,product,show branch 0 0 [] = var 0 from rfl,v]
  rfl

theorem counterexample_same (A : Ty) : counterexample A = Matching.counterexample A := by
  cases A with
  | arr X Y =>
    rw [counterexample]
    cases e : acceptsEndless Y with
    | false => exact (cap_first X e).symm
    | true =>
      cases a : supply (parts X) Y with
      | false => exact (identity_second e a).symm
      | true =>
        cases b : acceptsLambda Y with
        | false => rfl
        | true => exact (Matching.counterexample_iff.mpr
            (Coverage.common_iff.mp ((identity_only b).mpr a))).symm
  | _ => rfl

theorem viaChildren_same (A : Ty) : viaChildren A = Matching.viaChildren A := by
  have m (B : Ty) : Matching.viaChildren B = (Matching.counterexample B).isNone :=
    Bool.eq_iff_iff.mpr (Matching.viaChildren_iff.trans
      (Option.isNone_iff_eq_none.trans Matching.counterexample_iff).symm)
  cases A with
  | arr X Y =>
    rw [m,← counterexample_same,counterexample,viaChildren,m]
    cases acceptsEndless Y <;> cases supply (parts X) Y <;> cases acceptsLambda Y <;> rfl
  | _ => rfl

end HP.Quick
