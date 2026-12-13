import HP.Counter
import HP.Search
import HP.Quote

namespace HP
open Tm HP.Stream

/-- Recursively enumerable in the existential-witness formulation of
    lambda computability. The single closed program v must halt on every
    subject/witness pair in the stated domain, including invalid witnesses. -/
def EnumerableOn (domain P : Tm → Prop) : Prop :=
  ∃ v, Closed v ∧ ∀ t, domain t →
    TotalOn v (code t) ∧ (P t ↔ Accepts v (code t))

def RE (P : Tm → Prop) := EnumerableOn (fun _ => True) P

theorem RE.restrict (h : RE P) : EnumerableOn Closed P := by
  obtain ⟨v,g,e⟩ := h
  exact ⟨v,g,fun t _ => e t trivial⟩

/-- The argument of the outer abstraction appears under the stage's first lambda. -/
def diagonalBody (v : Tm) : Tm := lam (stage v (app diag (var 1)) 0)
def diagonal (v : Tm) := app (diagonalBody v) (code (diagonalBody v))

theorem diagonal_closed (h : Closed v) : Closed (diagonal v) := by
  apply Closed.app _ (code_closed _)
  simp [diagonalBody,Closed,stage,body,core,run,Scoped,(driver_closed h).scoped,
    diag_closed.scoped,(numeral_closed 0).scoped]

theorem diagonal_steps (h : Closed v) :
    Steps (diagonal v) (stage v (code (diagonal v)) 0) := by
  let D := diagonalBody v
  change Steps (app (lam (stage v (app diag (var 1)) 0)) (code D)) _
  apply Steps.trans Steps.beta
  simp only [inst,stage,body,core,run,sub,up,push_succ,push_zero,
    (driver_closed h).sub_eq, (numeral_closed 0).sub_eq,diag_closed.sub_eq,
    (code_closed D).ren_eq]
  exact (diag_spec D).right.left.left.lam

/-- The counterexample is constructed from v itself. -/
theorem diagonal_spec (h : Closed v) (g : TotalOn v (code (diagonal v))) :
    Hereditary (diagonal v) ↔ ¬ Accepts v (code (diagonal v)) :=
  hereditary_iff.trans ((diagonal_steps h).permutator.trans
    (Stream.complement h (code_closed _) g))

theorem not_enumerable_on_closed (agrees : ∀ t, Closed t → (P t ↔ Hereditary t)) :
    ¬ EnumerableOn Closed P := by
  rintro ⟨v,h,r⟩
  have c := diagonal_closed h
  obtain ⟨g,a⟩ := r _ c
  have e := a.symm.trans ((agrees _ c).trans (diagonal_spec h g))
  exact (fun n => n (e.mpr n)) (fun p => (e.mp p) p)

theorem not_re : ¬ RE Hereditary :=
  fun e => not_enumerable_on_closed (fun _ _ => Iff.rfl) e.restrict

theorem tlca_not_re : ¬ RE TLCA :=
  fun e => not_enumerable_on_closed (P := TLCA)
    (fun _ h => and_iff_right h) e.restrict

/-- A verifier cannot reach both boolean results by taking different reductions.
    Separate the two by testing their application to a good and a bad term. -/
theorem flags_distinct (a : Steps t (flag true)) (b : Steps t (flag false)) : False := by
  let bad := lam (fault 0)
  have left : Steps (run t swapTerm bad) swapTerm :=
    a.left.left.trans (Steps.trans (Steps.left Steps.beta) Steps.beta)
  have right : Steps (run t swapTerm bad) bad :=
    b.left.left.trans (Steps.trans (Steps.left Steps.beta) Steps.beta)
  have g := right.tests.mp (left.tests.mpr (depth_iff.mp (swap_all 0)))
  have f := fault_depth.mp (test_lam.mp g)
  exact Nat.not_succ_le_zero _ f

theorem Answers.true_iff (h : Answers t P) : Steps t (flag true) ↔ P := by
  obtain ⟨b,w,e⟩ := h
  constructor
  · intro g
    cases b with
    | true => exact e.mp rfl
    | false => exact (flags_distinct g w).elim
  · intro p; rw [e.mpr p] at w; exact w

theorem Machine.enumerable {α : Type} {M : Machine α} (E : M.Effective code) :
    EnumerableOn Closed M.Recognizes := by
  refine ⟨Search.program E, Search.program_closed E,?_⟩
  intro t ht
  have h := Search.program_spec E t ht (code_closed t)
  constructor
  · intro k
    obtain ⟨b,w,_⟩ := h k
    exact ⟨b,w⟩
  · constructor
    · rintro ⟨s,g,a⟩
      obtain ⟨k,r⟩ := M.finite_iff.mp g
      exact ⟨k,(h k).true_iff.mpr ⟨s,r,a⟩⟩
    · rintro ⟨k,w⟩
      obtain ⟨s,r,a⟩ := (h k).true_iff.mp w
      exact ⟨s,M.finite_iff.mpr ⟨k,r⟩,a⟩

/-- Even a single fixed target with an arbitrary context is impossible if
    finite derivation trees have effective local verification. -/
theorem no_finitary {α : Type} (M : Machine α) (E : M.Effective code) :
    ¬ (∀ t, Closed t → (M.Recognizes t ↔ Hereditary t)) :=
  fun e => not_enumerable_on_closed e (Machine.enumerable E)

theorem no_single_type {α C T : Type} (M : Machine α) (E : M.Effective code)
    (typing : C → Tm → T → Prop) (target : T)
    (verifies : ∀ t, Closed t → (M.Recognizes t ↔ ∃ ctx, typing ctx t target)) :
    ¬ (∀ t, Closed t → ((∃ ctx, typing ctx t target) ↔ Hereditary t)) :=
  fun e => no_finitary M E (fun t h => (verifies t h).trans (e t h))

end HP
