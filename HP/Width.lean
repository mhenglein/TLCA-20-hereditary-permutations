import HP.Characterization

/-! A uniform bound for arguments of a variable in an arbitrary context.
    Intersections are unrestricted, including on the variable itself. -/
namespace HP.Family
open Tm Ty

def weight : Ty → Nat
  | .top => 0
  | .q _ | .p _ => 1
  | .meet a b => max (weight a) (weight b)
  | .arr a b => weight a + weight b + 1

theorem perm_weight (p : xs.Perm ys) :
    weight (arrows xs C) = weight (arrows ys C) := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [arrows_cons,weight,ih]
  | swap => simp only [arrows_cons,weight]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem pair_weight {xs : List Link} (s : ∀ x ∈ xs, weight x.1 = weight x.2) :
    weight (arrows (xs.map Prod.fst) C) = weight (arrows (xs.map Prod.snd) C) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, arrows_cons, weight, s x (by simp), ih (fun y m => s y (by simp [m]))]

theorem link_weight (g : Rel d A B) : weight A = weight B := by
  induction g with
  | zero => rfl
  | next _ _ p ih => exact (perm_weight (p.map Prod.snd)).trans (pair_weight ih).symm

def Bound (Γ : List Ty) (i N : Nat) := ∀ A, Γ[i]? = some A → weight A ≤ N

theorem shift (g : Bound Γ i N) (B : Ty) : Bound (B :: Γ) (i+1) N :=
  fun A h => g A (by simpa using h)

theorem first (h : weight A ≤ N) : Bound (A :: Γ) 0 N := by
  intro B e
  have : A = B := by simpa using e
  exact this ▸ h

/-- A nontrivial demand on a neutral term pays for every argument from
    the type of its head. The top rule can evade the bound only at weight zero. -/
theorem charge (g : Bound Γ i N) (h : Has Γ (apps (.var i) ts) A) :
    weight A = 0 ∨ weight A + ts.length ≤ N := by
  generalize he : apps (.var i) ts = t at h
  induction h generalizing ts with
  | var h =>
    induction ts using snocInd with
    | nil =>
      change Tm.var _ = Tm.var _ at he
      cases he
      exact .inr (g _ h)
    | snoc => rw [apps_single] at he; cases he
  | app _ _ ih _ =>
    induction ts using snocInd with
    | nil => cases he
    | snoc xs a _ =>
      rw [apps_single] at he
      have w := ih g (Tm.app.inj he).1
      simp only [weight,List.length_append,List.length_cons,List.length_nil] at w ⊢
      omega
  | intro _ _ ih jh =>
    have u := ih g he
    have v := jh g he
    rw [weight]
    omega
  | fst _ ih | snd _ ih =>
    have u := ih g he
    rw [weight] at u
    omega
  | top => exact .inl rfl
  | lam | perm => exact ((neu_stop _ _).2 _ he).elim

theorem transfer (g : Bound Γ i N)
    (f : ∀ X, weight X ≤ N → Has Γ t X → Has Γ u X)
    (h : Has Γ (.app (.var i) t) A) : Has Γ (.app (.var i) u) A := by
  generalize he : Tm.app (.var i) t = a at h
  induction h with
  | app v w _ _ =>
    cases he
    have b := charge (ts := []) g v
    rw [weight] at b
    exact .app v (f _ (by omega) w)
  | intro _ _ ih jh => exact .intro (ih g f he) (jh g f he)
  | fst _ ih => exact .fst (ih g f he)
  | snd _ ih => exact .snd (ih g f he)
  | top => exact .top
  | _ => cases he

end HP.Family
