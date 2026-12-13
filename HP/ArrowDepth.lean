import HP.Families
import HP.Worked

/-! Marker-free types can inspect arbitrarily deep unary chains. -/
namespace HP.ArrowDepth
open Tm Ty Family

def req : Nat → Ty
  | 0 => .top
  | n+1 => .arr (req n) (.arr .top .top)

def target (n : Nat) := Ty.arr (req n) (req n)

theorem sufficient (h : PS d 0 t) (v : Γ[0]? = some (req d)) : Has Γ t (req d) := by
  induction d generalizing Γ t with
  | zero => exact .top
  | succ d ih =>
    obtain ⟨m,ts,w,xs,p,s⟩ := h
    apply w.steps.typed.mpr
    have e := s.length_eq.symm.trans (p.length_eq.trans List.length_range)
    cases m with
    | zero =>
      cases List.eq_nil_of_length_eq_zero e
      exact .var v
    | succ m =>
      cases m with
      | succ m => exact .lam (.lam .top)
      | zero =>
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
        cases singleton_labels p
        cases s with
        | cons b =>
          exact .lam (.app (.var (A := req (d+1)) (by simpa using v)) (ih b rfl))

theorem enough (h : Test d t) : Has [] t (target d) := by
  obtain ⟨b,w,a⟩ := h
  exact (wh_iff w).mpr (.lam (sufficient a rfl))

theorem all_good (h : Hereditary t) (d : Nat) : Has [] t (target d) :=
  enough ((hereditary_iff.mp h d).reduceDepth (Nat.le_succ _))

theorem plain_var (h : Has Γ t C) (e : t = var i)
    (s : Γ[i]? = some (.arr X Y)) (p : Proj path C (.arr U V)) : X = U := by
  induction h generalizing path with
  | var q =>
    cases e
    have a := Option.some.inj (q.symm.trans s)
    cases a
    cases p
    rfl
  | intro _ _ ih jh =>
    cases p with
    | fst a => exact ih e s a
    | snd a => exact jh e s a
  | fst _ ih => exact ih e s (.fst p)
  | snd _ ih => exact ih e s (.snd p)
  | top => cases p
  | _ => cases e

theorem plain_app (h : Has Γ t C) (e : t = app (var i) a)
    (s : Γ[i]? = some (.arr X Y)) (p : Proj path C (.arr U V)) : Has Γ a X := by
  induction h generalizing path with
  | app f u =>
    cases e
    cases plain_var f rfl s .nil
    exact u
  | intro _ _ ih jh =>
    cases p with
    | fst a => exact ih e s a
    | snd a => exact jh e s a
  | fst _ ih => exact ih e s (.fst p)
  | snd _ ih => exact ih e s (.snd p)
  | top => cases p
  | _ => cases e

/-- A node of arity one forces the next argument check. -/
theorem child (h : Has (req (n+1)::Γ) (unary t) (req (n+1))) :
    Has (req n :: req (n+1)::Γ) t (req n) :=
  plain_app (has_lam_arr h) rfl (Y := .arr .top .top) rfl .nil

theorem no_arrow (h : Has Γ diverge (.arr A B)) : False := by
  rcases (Semantics.realize h).1 with ⟨b,w⟩ | ⟨i,ts,w⟩
  · cases diverge_stuck w
  · exact no_head_diverge (.neu w)

def loopAt (n : Nat) := lam (chain n diverge)
theorem loop_closed (n : Nat) : Closed (loopAt n) :=
  scoped_chain n (fun _ => (show Closed diverge by simp [Closed,Scoped,diverge,self]).scoped _) 0

theorem loop_test (n : Nat) : Test n (loopAt n) := by
  apply test_lam.mpr
  induction n with
  | zero => trivial
  | succ n ih => exact (unary_node (R := PS n) (head_unary _)).mpr ih

theorem fails_at (n k : Nat) (Γ : List Ty)
    (h : Has (req (n+k+1)::Γ) (chain n diverge) (req (n+k+1))) : False := by
  induction n generalizing Γ with
  | zero => exact no_arrow h
  | succ n ih =>
    rw [Nat.succ_add] at h
    exact ih _ (child h)

/-- The marker-free targets detect exactly the same cutoff as the markers
    on this particular sequence of closed terms. -/
theorem loop_iff : Has [] (loopAt n) (target d) ↔ d ≤ n := by
  constructor
  · intro h
    by_cases e : d ≤ n
    · exact e
    · have v : d = n+(d-n-1)+1 := by omega
      rw [v] at h
      exact (fails_at _ _ _ (has_lam_arr h)).elim
  · exact fun le => enough ((loop_test n).reduceDepth le)

theorem all_arrows_miss (n d : Nat) : Has [] (bad n) (target d) :=
  common_arrow (X := req d) (Y := req d) (fun _ _ f => all_good f.hereditary d) n

end HP.ArrowDepth
