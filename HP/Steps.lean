import HP.Types

namespace HP
open Tm

inductive Steps : Tm → Tm → Prop where
  | refl : Steps t t
  | cons : Beta t u → Steps u v → Steps t v

theorem Steps.trans (h : Steps t u) (g : Steps u v) : Steps t v := by
  induction h with
  | refl => exact g
  | cons a _ ih => exact .cons a (ih g)

theorem Steps.beta : Steps (app (lam b) a) (inst b a) := .cons .beta .refl

theorem Steps.left (h : Steps t u) : Steps (app t a) (app u a) := by
  induction h with
  | refl => exact .refl
  | cons a _ ih => exact .cons (.left a) ih

theorem Steps.right (h : Steps t u) : Steps (app a t) (app a u) := by
  induction h with
  | refl => exact .refl
  | cons a _ ih => exact .cons (.right a) ih

theorem Steps.app (h : Steps t u) (g : Steps m n) : Steps (.app t m) (.app u n) :=
  h.left.trans g.right

theorem Steps.lam (h : Steps t u) : Steps (.lam t) (.lam u) := by
  induction h with
  | refl => exact .refl
  | cons a _ ih => exact .cons (.lam a) ih

theorem Scoped.ren_id (h : Scoped k t) (r : Nat → Nat) (e : ∀ i, i < k → r i = i) :
    ren r t = t := by
  induction t generalizing k r with
  | var i => rw [ren, e i h]
  | app m n ih jh => rw [ren, ih h.1 r e, jh h.2 r e]
  | lam b ih =>
    rw [ren, ih (k := k+1) h _ ?_]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [liftR, e i (Nat.lt_of_succ_lt_succ hi)]

theorem Scoped.sub_id (h : Scoped k t) (s : Nat → Tm) (e : ∀ i, i < k → s i = var i) :
    sub s t = t := by
  induction t generalizing k s with
  | var i => exact e i h
  | app m n ih jh => rw [sub, ih h.1 s e, jh h.2 s e]
  | lam b ih =>
    rw [sub, ih (k := k+1) h _ ?_]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [up, e i (Nat.lt_of_succ_lt_succ hi), ren]

theorem Closed.ren_eq (h : Closed t) (r : Nat → Nat) : ren r t = t :=
  Scoped.ren_id h r (by intros; omega)

theorem Closed.sub_eq (h : Closed t) (s : Nat → Tm) : sub s t = t :=
  Scoped.sub_id h s (by intros; omega)

theorem Closed.scoped (h : Closed t) (k : Nat) : Scoped k t := by
  suffices ∀ (u : Tm) (i j : Nat), i ≤ j → Scoped i u → Scoped j u from this t 0 k (Nat.zero_le _) h
  intro u
  induction u with
  | var i => exact fun _ _ le a => Nat.lt_of_lt_of_le a le
  | app m n ih jh => exact fun _ _ le h => ⟨ih _ _ le h.1, jh _ _ le h.2⟩
  | lam b ih => exact fun _ _ le h => ih _ _ (Nat.succ_le_succ le) h

theorem Closed.app (h : Closed t) (g : Closed u) : Closed (.app t u) := ⟨h,g⟩

end HP
