import HP.Meta
import HP.Full
import HP.WeakNormalization

namespace HP
open Tm Ty

private def Reflects (r : Nat → Nat) (Γ Δ : List Ty) :=
  ∀ (i : Nat) A, Δ[r i]? = some A → Γ[i]? = some A

private theorem Reflects.under (f : Reflects r Γ Δ) : Reflects (liftR r) (A::Γ) (A::Δ) := by
  rintro (_|i) T h
  · exact h
  · exact f i T h

private theorem unrename (h : Has Δ (ren r m) A) (f : Reflects r Γ Δ) : Has Γ m A := by
  generalize e : ren r m = u at h
  induction h generalizing Γ r m with
  | var a =>
    cases m <;> simp [ren] at e
    subst_vars
    exact .var (f _ _ a)
  | lam _ ih =>
    cases m <;> simp [ren] at e
    exact .lam (ih f.under e)
  | app _ _ ih jh =>
    cases m <;> simp [ren] at e
    exact .app (ih f e.1) (jh f e.2)
  | intro _ _ ih jh => exact .intro (ih f e) (jh f e)
  | fst _ ih => exact .fst (ih f e)
  | snd _ ih => exact .snd (ih f e)
  | top => exact .top
  | perm a _ ih =>
    cases m <;> simp [ren] at e
    exact .perm a (ih f.under e)

private theorem var_zero (h : Has (A::Γ) (.var 0) B) : Has (A::Δ) (.var 0) B := by
  generalize e : A::Γ = G at h
  generalize v : Tm.var 0 = t at h
  induction h with
  | var a =>
    cases v; cases e
    exact .var a
  | intro _ _ ih jh => exact .intro (ih e v) (jh e v)
  | fst _ ih => exact .fst (ih e v)
  | snd _ ih => exact .snd (ih e v)
  | top => exact .top
  | _ => cases v

/-- D X is the source context if the removed slot is restored with type X.
    Lifting under a binder preserves both projection maps and the variable case. -/
private structure Restore (Γ : List Ty) (n : Tm) (Δ : List Ty)
    (D : Ty → List Ty) (s : Nat → Tm) : Prop where
  left : ∀ X Y, SubMap (D X) (D (meet X Y)) var
  right : ∀ X Y, SubMap (D Y) (D (meet X Y)) var
  atom : ∀ i T, Has Δ (s i) T → ∃ X, Has Γ n X ∧ Has (D X) (.var i) T

private theorem Restore.start : Restore Γ n Γ (fun X => X::Γ) (push n var) where
  left := by
    rintro X Y (_|i) T h
    · simp at h; subst T; exact .fst (.var rfl)
    · exact .var h
  right := by
    rintro X Y (_|i) T h
    · simp at h; subst T; exact .snd (.var rfl)
    · exact .var h
  atom := by
    rintro (_|i) T h
    · exact ⟨_,h,.var rfl⟩
    · exact ⟨.top,.top,rename_succ .top (m := .var i) h⟩

private theorem Restore.under (u : Restore Γ n Δ D s) (A : Ty) :
    Restore Γ n (A::Δ) (fun X => A::D X) (up s) where
  left := by
    intro X Y
    have id : up var = var := by funext i; cases i <;> rfl
    simpa only [id] using subMap_up (u.left X Y) A
  right := by
    intro X Y
    have id : up var = var := by funext i; cases i <;> rfl
    simpa only [id] using subMap_up (u.right X Y) A
  atom := by
    rintro (_|i) T h
    · exact ⟨.top,.top,var_zero h⟩
    · have g : Has Δ (s i) T := unrename (r := Nat.succ) h (fun _ _ a => a)
      obtain ⟨X,a,b⟩ := u.atom i T g
      exact ⟨X,a,rename_succ _ b⟩

private theorem retype (map : SubMap Γ Δ var) (h : Has Γ t A) : Has Δ t A := by
  simpa only [Semantics.identity] using sub_has var map h

private theorem restore_sub (u : Restore Γ n Δ D s) (h : Has Δ (sub s m) T) :
    ∃ X, Has Γ n X ∧ Has (D X) m T := by
  generalize e : sub s m = t at h
  induction h generalizing m D s with
  | var a =>
    cases m with
    | var i => rw [sub] at e; exact u.atom i _ (e.symm ▸ Has.var a)
    | _ => cases e
  | lam b ih =>
    cases m with
    | var i => rw [sub] at e; exact u.atom i _ (e.symm ▸ Has.lam b)
    | app => cases e
    | lam =>
      obtain ⟨X,a,v⟩ := ih (u.under _) (Tm.lam.inj e)
      exact ⟨X,a,.lam v⟩
  | app a b ih jh =>
    cases m with
    | var i => rw [sub] at e; exact u.atom i _ (e.symm ▸ Has.app a b)
    | lam => cases e
    | app =>
      obtain ⟨X,g,v⟩ := ih u (Tm.app.inj e).1
      obtain ⟨Y,h,w⟩ := jh u (Tm.app.inj e).2
      exact ⟨_,.intro g h,.app (retype (u.left X Y) v) (retype (u.right X Y) w)⟩
  | intro _ _ ih jh =>
    obtain ⟨X,g,v⟩ := ih u e
    obtain ⟨Y,h,w⟩ := jh u e
    exact ⟨_,.intro g h,.intro (retype (u.left X Y) v) (retype (u.right X Y) w)⟩
  | fst _ ih =>
    obtain ⟨X,g,v⟩ := ih u e
    exact ⟨X,g,.fst v⟩
  | snd _ ih =>
    obtain ⟨X,g,v⟩ := ih u e
    exact ⟨X,g,.snd v⟩
  | top => exact ⟨.top,.top,.top⟩
  | perm r b ih =>
    cases m with
    | var i => rw [sub] at e; exact u.atom i _ (e.symm ▸ Has.perm r b)
    | app => cases e
    | lam =>
      obtain ⟨X,a,v⟩ := ih (u.under _) (Tm.lam.inj e)
      exact ⟨X,a,.perm r v⟩

theorem anti_substitution (h : Has Γ (inst b n) T) : ∃ X, Has Γ n X ∧ Has (X::Γ) b T :=
  restore_sub Restore.start h

private def Improves (m n : Tm) := ∀ {Γ A}, Has Γ n A → Has Γ m A

private theorem Improves.app (f : Improves m u) (g : Improves n v) :
    Improves (app m n) (app u v) := by
  intro Γ A h
  generalize e : Tm.app u v = t at h
  induction h with
  | app a b => cases e; exact .app (f a) (g b)
  | intro _ _ ih jh => exact .intro (ih e) (jh e)
  | fst _ ih => exact .fst (ih e)
  | snd _ ih => exact .snd (ih e)
  | top => exact .top
  | _ => cases e

private theorem Improves.lam (f : Improves m n) : Improves (lam m) (lam n) := by
  intro Γ A h
  generalize e : Tm.lam n = t at h
  induction h with
  | lam a => cases e; exact .lam (f a)
  | perm r a => cases e; exact .perm r (f a)
  | intro _ _ ih jh => exact .intro (ih e) (jh e)
  | fst _ ih => exact .fst (ih e)
  | snd _ ih => exact .snd (ih e)
  | top => exact .top
  | _ => cases e

theorem beta_backward (w : Beta t u) (h : Has Γ u A) : Has Γ t A := by
  suffices Improves t u from this h
  clear h
  induction w with
  | beta =>
    intro Γ A a
    obtain ⟨_,n,b⟩ := anti_substitution a
    exact .app (.lam b) n
  | left _ ih => exact ih.app (fun a => a)
  | right _ ih => exact Improves.app (fun a => a) ih
  | lam _ ih => exact ih.lam

theorem beta_iff (w : Beta t u) : Has Γ t A ↔ Has Γ u A :=
  ⟨beta_forward w,beta_backward w⟩

theorem Steps.typed (w : Steps t u) : Has Γ t A ↔ Has Γ u A := by
  induction w with
  | refl => rfl
  | cons a _ ih => exact (beta_iff a).trans ih

theorem wh_iff (w : WH t u) : Has Γ t A ↔ Has Γ u A := w.steps.typed

end HP
