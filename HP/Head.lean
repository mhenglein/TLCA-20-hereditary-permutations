import HP.Syntax

namespace HP
open Tm

theorem Weak.unique (h : Weak t u) (g : Weak t v) : u = v := by
  induction h generalizing v with
  | beta =>
    cases g with
    | beta => rfl
    | left h => cases h
  | left h ih =>
    cases g with
    | beta => cases h
    | left g => rw [ih g]

theorem WH.cancel (w : WH t u) (g : WH t v) (stop : ∀ w, ¬ Weak v w) : WH u v := by
  induction w with
  | refl => exact g
  | step s _ ih =>
    cases g with
    | refl => exact (stop _ s).elim
    | step a b => cases s.unique a; exact ih b

theorem WH.lam_unique (h : WH t (lam b)) (g : WH t (lam c)) : b = c := by
  cases h.cancel g (by intro w e; cases e) with
  | refl => rfl
  | step e _ => cases e

theorem apps_append : apps t (xs ++ ys) = apps (apps t xs) ys := List.foldl_append
theorem apps_single : apps t (xs ++ [a]) = app (apps t xs) a := by rw [apps_append]; rfl

@[elab_as_elim] theorem snocInd {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) : motive xs := by
  suffices ∀ ys, motive (List.reverse ys) by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact snoc _ x ih

theorem neu_stop (i : Nat) (ts : List Tm) :
    (∀ w, ¬ Weak (apps (var i) ts) w) ∧ (∀ b, apps (var i) ts ≠ lam b) := by
  induction ts using snocInd with
  | nil => constructor <;> intro z h <;> cases h
  | snoc ts a ih =>
    rw [apps_single]
    refine ⟨?_, fun _ h => by cases h⟩
    generalize he : apps (var i) ts = t
    intro w h
    cases h with
    | beta => exact ih.2 _ he
    | left h => subst t; exact ih.1 _ h

def unroll : Tm → List Tm → Tm × List Tm
  | app t a, xs => unroll t (a :: xs)
  | t, xs => (t, xs)

theorem unroll_apps (t : Tm) (xs ys : List Tm) :
    unroll (apps t xs) ys = unroll t (xs ++ ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (app t a)

theorem apps_inj (h : apps (var i) ts = apps (var j) us) : i = j ∧ ts = us := by
  have e := congrArg (fun t => unroll t []) h
  simpa [unroll_apps, unroll] using e

theorem Head.of_wh (w : WH t u) (h : Head u l i ts) : Head t l i ts := by
  cases h with
  | neu g => exact .neu (w.trans g)
  | lam g h => exact .lam (w.trans g) h

theorem Head.after_wh (h : Head t l i ts) (w : WH t u) : Head u l i ts := by
  cases h with
  | neu g => exact .neu (w.cancel g (neu_stop _ _).1)
  | lam g h => exact .lam (w.cancel g (by intro x e; cases e)) h

theorem WH.neu_not_lam (n : WH t (apps (var i) ts)) (g : WH t (lam b)) : False := by
  have h := n.cancel g (by intro x e; cases e)
  generalize he : apps (var i) ts = u at h
  cases h with
  | refl => exact (neu_stop i ts).2 _ he
  | step e _ => subst u; exact (neu_stop i ts).1 _ e

theorem Head.unique (h : Head t l i ts) (g : Head t m j us) :
    l = m ∧ i = j ∧ ts = us := by
  induction h generalizing m j us with
  | @neu t i ts n =>
    cases g with
    | lam w _ => exact (n.neu_not_lam w).elim
    | neu w =>
      refine ⟨rfl, apps_inj ?_⟩
      have a := n.cancel w (neu_stop _ _).1
      generalize he : apps (var i) ts = u at a
      cases a with
      | refl => rfl
      | step e _ => subst u; exact ((neu_stop i ts).1 _ e).elim
  | lam w _ ih =>
    cases g with
    | neu n => exact (n.neu_not_lam w).elim
    | lam v a =>
      cases w.lam_unique v
      obtain ⟨rfl, rfl, rfl⟩ := ih a
      exact ⟨rfl, rfl, rfl⟩

end HP
