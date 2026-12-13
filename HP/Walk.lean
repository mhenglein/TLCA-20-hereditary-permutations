import HP.Children

/-! Transport under a block of lambdas. With a bounded head, opening
    a marker creates a new link. Its declaration goes to this binder's
    unique child and its demand guides the remaining binders. -/
namespace HP.Deep
open Tm Decision

def Markers (X X' : Ty) (us ts : List Tm) (extra : Nat) :=
  ∀ (Γ Δ : List Ty) (i m j : Nat), m+1 ≤ us.length →
    Γ[i]? = some X → Δ[i]? = some X' → Has Γ (branch i (m+1) us) (.p j) →
    Has Δ (branch i (m+1+extra) ts) (.p j)

theorem walk (c : Children n s js us ts)
    (z : Track (n+1) l false (args s js) X X') (r : l = true → Markers X X' us ts 0)
    (a : m ≤ us.length) (v : Γ[i]? = some X) (w : Δ[i]? = some X')
    (sl : Slots n l s js m Γ Δ) (y : Track (n+1) (!l) true (order m s) Y Y')
    (h : Has Γ (branch i m us) Y) : Has Δ (branch i m ts) Y' := by
  induction m generalizing i Γ Δ Y Y' with
  | zero =>
    obtain ⟨_,u⟩ := c.apply sl (.var v w z)
    exact u.finish y h
  | succ m ih =>
    induction Y generalizing Y' with
    | top => rw [y.top]; exact .top
    | q => exact (has_lam_q h).elim
    | meet A B u t =>
      obtain ⟨rfl,x,x'⟩ := y.meet
      exact .intro (u x (.fst h)) (t x' (.snd h))
    | arr A B =>
      obtain ⟨C,D,rfl,x,x'⟩ := y.arr
      rw [order_tail] at x'
      unfold branch at h ⊢
      rw [show i+(m+1)=i+1+m by omega] at h ⊢
      exact .lam (ih (i := i+1) (by omega) (by simpa using v) (by simpa using w)
        (sl.push x) x' (has_lam_arr h))
    | p j =>
      rw [y.marker]
      cases l with
      | true => exact r rfl Γ Δ i m j a v w h
      | false =>
        unfold branch at h ⊢
        rw [show i+(m+1)=i+1+m by omega] at h ⊢
        obtain ⟨A,B,link,f⟩ := has_lam_p h
        obtain ⟨C,D,link',x,t⟩ := retune link n (n+1) (Nat.le_refl _) (by omega) (s m)
          (.keep (args s js) (order m s))
        have v' : (A::Γ)[i+1]? = some X := by simpa using v
        have y' := demand (n := n+1) (l := false) (p := .cut 0) (m := m) (ts := us)
          (g := .keep (args s js) (order m s)) (X' := X') (Y' := D) (by omega) v'
          (.inl z.rigid) (.inr ⟨rfl,_,t⟩) (by omega) f
        exact .perm link' (ih (i := i+1) (by omega) v' (by simpa using w)
          (sl.push (.inr ⟨rfl,_,x⟩)) y' f)

/-- When the old head is bounded, even a wide declaration introduced
    by a marker can only be used below a retained node. -/
theorem wide_small (b : 0 < n) (v : Γ[i]? = some X) (x : Small n X X')
    (y : Adapt n true true g Y Y') (a : us.length = k) (z : n ≤ k) (e : k ≤ m)
    (h : Has Γ (branch i k us) Y) : Has Δ (branch i m ts) Y' := by
  have t := demand (l := false) (p := .cut 0) (ts := us) (m := k) (X' := X')
    b v (.inl x) y (Nat.le_of_eq a.symm) h
  have l := x.1
  rcases t with ⟨r,rfl⟩|⟨_,k,ds,ds',rfl,_,_⟩
  · exact Uniform.long_enough (m := m) (Uniform.wide_end v (by omega) h (by omega))
      (by omega)
  · exact (Nat.not_le_of_gt (show span X < us.length by omega) (Uniform.tagged_limit v h)).elim

theorem wide_large (r : Markers X X' us ts extra)
    (a : m ≤ us.length) (v : Γ[i]? = some X) (w : Δ[i]? = some X')
    (b : span Y < m) (h : Has Γ (branch i m us) Y) :
    Has Δ (branch i (m+extra) ts) Y := by
  induction Y generalizing Γ Δ i m with
  | top => exact .top
  | meet P Q u t =>
    rw [span] at b
    exact .intro (u a v w (by omega) (.fst h)) (t a v w (by omega) (.snd h))
  | q =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ => exact (has_lam_q h).elim
  | p j =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ m => exact r Γ Δ i m j a v w h
  | arr A B _ ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ m =>
      rw [span] at b
      unfold branch at h ⊢
      rw [show i+(m+1)=i+1+m by omega] at h
      rw [show m+1+extra=m+extra+1 by omega,show i+(m+extra+1)=i+1+(m+extra) by omega]
      exact .lam (ih (m := m) (i := i+1) (Γ := A::Γ) (Δ := A::Δ)
        (by omega) (by simpa using v) (by simpa using w) (by omega) (has_lam_arr h))

end HP.Deep
