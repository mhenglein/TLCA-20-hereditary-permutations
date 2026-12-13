import HP.Decide

/-! Tests valid for any type, even when deep positive markers occur.
    They can settle a query before the general finite search. -/
namespace HP.Decision
open Tm Family

def emptyDemand : Ty → Bool
  | .top => true
  | .meet A B => emptyDemand A && emptyDemand B
  | _ => false

def acceptsLambda : Ty → Bool
  | .top => true
  | .arr _ B => emptyDemand B
  | .meet A B => acceptsLambda A && acceptsLambda B
  | _ => false

def acceptsEndless : Ty → Bool
  | .top => true
  | .arr _ B => acceptsEndless B
  | .meet A B => acceptsEndless A && acceptsEndless B
  | _ => false

theorem empty_ok (e : emptyDemand A = true) : Has Γ t A := by
  induction A with
  | top => exact .top
  | meet A B ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    exact .intro (ih a) (jh b)
  | _ => cases e

theorem lambda_ok (e : acceptsLambda A = true) : Has Γ (lam b) A := by
  induction A with
  | top => exact .top
  | arr => exact .lam (empty_ok e)
  | meet A B ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    exact .intro (ih a) (jh b)
  | _ => cases e

theorem endless_iff : Has Γ endless A ↔ acceptsEndless A = true := by
  induction A generalizing Γ with
  | top => exact iff_of_true .top rfl
  | meet X Y ih jh =>
    rw [acceptsEndless,Bool.and_eq_true,← ih (Γ := Γ),← jh (Γ := Γ)]
    exact ⟨fun h => ⟨.fst h,.snd h⟩,fun h => .intro h.1 h.2⟩
  | arr X Y _ ih =>
    rw [wh_iff unfold_endless,acceptsEndless,← ih (Γ := X::Γ)]
    exact ⟨has_lam_arr,.lam⟩
  | q =>
    rw [wh_iff unfold_endless]
    exact iff_of_false has_lam_q (by simp [acceptsEndless])
  | p =>
    apply iff_of_false _ (by simp [acceptsEndless])
    intro h
    obtain ⟨_,_,r,g⟩ := has_lam_p ((wh_iff unfold_endless).mp h)
    cases r with
    | next =>
      obtain ⟨_,_,_,w⟩ := has_head_q g
      exact endless_no_head w

def identity := lam (var 0)

theorem identity_iff : supply (parts X) Y = true ↔ Has [] identity (.arr X Y) := by
  simp only [supply,List.all_eq_true,List.contains_iff_mem]
  constructor
  · exact fun h => .lam (from_parts (fun _ m => part_typed (.var rfl) (h _ m)))
  · intro h B m
    rcases origins (has_lam_arr h) m with ⟨_,A,e,v,a⟩|⟨_,_,_,_,e,_⟩|⟨_,e⟩ <;> cases e
    cases Option.some.inj (show some X = some A from v)
    exact a

theorem identity_only (h : acceptsLambda Y = true) :
    Common (.arr X Y) ↔ supply (parts X) Y = true := by
  rw [identity_iff]
  constructor
  · exact fun g => g _ (Nat.zero_lt_succ _) ⟨_,1,.refl,var_height _⟩
  · intro a t _ f
    obtain ⟨b,w,m,ts,v,xs,p,e⟩ := Coverage.through_all f.hereditary 1
    apply (wh_iff w).mpr
    apply Has.lam
    apply v.steps.typed.mpr
    cases m with
    | zero =>
      have lt := e.length_eq.symm.trans (p.length_eq.trans List.length_range)
      cases List.eq_nil_of_length_eq_zero lt
      exact has_lam_arr a
    | succ => exact lambda_ok h

def tooWide (X Y : Ty) := lam (wide (weight (.arr X Y)+1))

theorem wide_failure (e : acceptsEndless Y = false) : Counter (.arr X Y) (tooWide X Y) := by
  let n := weight (.arr X Y)
  obtain ⟨a,b⟩ := good 0 (n+1)
  refine ⟨a,b,?_⟩
  intro c
  have f : Bound [X] 0 n := first (by unfold n; rw [weight]; omega)
  have g := chain_transfer (n := 0) (Nat.lt_succ_self n) f
    (A := Y) (by unfold n; rw [weight]; omega) (has_lam_arr c)
  have t := endless_iff.mp g
  simp [e] at t

/-- Combine two judgments, retaining a negative witness even if the
    other conjunct was outside the decided fragment. -/
def combine : Answer → Answer → Answer
  | .no t, _ => .no t
  | _, .no t => .no t
  | .yes, .yes => .yes
  | _, _ => .unsupported

def solve : Ty → Answer
  | .meet X Y => combine (solve X) (solve Y)
  | .arr X Y =>
    if supply (parts X) Y then
      if acceptsLambda Y then .yes
      else if acceptsEndless Y then classify (.arr X Y) else .no (tooWide X Y)
    else .no identity
  | A => classify A

def Correct (A : Ty) : Answer → Prop
  | .yes => Common A
  | .no t => Counter A t
  | .unsupported => supported A = false

theorem classify_correct (A : Ty) : Correct A (classify A) := by
  cases h : classify A with
  | yes => exact Coverage.common_iff.mpr (yes_iff.mp h).2
  | no => exact (no_sound h).2
  | unsupported => exact unsupported_iff.mp h

theorem combine_ok (a : Correct X u) (b : Correct Y v) :
    Correct (.meet X Y) (combine u v) := by
  have l {t} (c : Counter X t) : Counter (.meet X Y) t :=
    ⟨c.1,c.2.1,fun h => c.2.2 (.fst h)⟩
  have r {t} (c : Counter Y t) : Counter (.meet X Y) t :=
    ⟨c.1,c.2.1,fun h => c.2.2 (.snd h)⟩
  cases u with
  | no => exact l a
  | yes =>
    cases v with
    | yes => exact meet_common.mpr ⟨a,b⟩
    | no => exact r b
    | unsupported =>
      change supported Y = false at b
      change supported (.meet X Y) = false
      simp [supported,b]
  | unsupported =>
    change supported X = false at a
    cases v with
    | no => exact r b
    | yes | unsupported =>
      change supported (.meet X Y) = false
      simp [supported,a]

theorem solve_correct (A : Ty) : Correct A (solve A) := by
  induction A with
  | meet X Y ih jh => exact combine_ok ih jh
  | arr X Y =>
    rw [solve]
    split
    · rename_i good
      split
      · rename_i h
        exact (identity_only h).mpr good
      · split
        · exact classify_correct _
        · rename_i e
          exact wide_failure (by simpa using e)
    · rename_i e
      exact ⟨Nat.zero_lt_succ _,⟨_,1,.refl,var_height _⟩,fun h => e (identity_iff.mpr h)⟩
  | _ => exact classify_correct _

theorem solve_yes (h : solve A = .yes) :
    ∀ t, Closed t → Hereditary t → Has [] t A := by
  have f := solve_correct A
  rw [h] at f
  exact Coverage.common_iff.mp f

theorem solve_no (h : solve A = .no t) : Counter A t := by
  have f := solve_correct A
  rw [h] at f
  exact f

theorem solve_complete (s : supported A = true) :
    solve A = .yes ↔ ∀ t, Closed t → Hereditary t → Has [] t A := by
  refine ⟨solve_yes,?_⟩
  intro g
  have a := solve_correct A
  cases h : solve A with
  | yes => rfl
  | no t =>
    obtain ⟨c,f,e⟩ := solve_no h
    exact (e (g t c f.hereditary)).elim
  | unsupported =>
    rw [h] at a
    exact (Bool.noConfusion (s.symm.trans a))

end HP.Decision
