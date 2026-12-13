import HP.Spine

namespace HP
open Tm Ty

namespace Semantics

theorem ren_ren (t : Tm) (r q : Nat → Nat) :
    ren r (ren q t) = ren (r ∘ q) t := by
  induction t generalizing r q with
  | var => rfl
  | app _ _ ih jh => rw [ren, ren, ren, ih, jh]
  | lam b ih =>
    simp only [ren, ih]
    have : liftR r ∘ liftR q = liftR (r ∘ q) := by funext i; cases i <;> rfl
    rw [this]

theorem sub_ren (t : Tm) (s : Nat → Tm) (r : Nat → Nat) :
    sub s (ren r t) = sub (s ∘ r) t := by
  induction t generalizing s r with
  | var => rfl
  | app _ _ ih jh => simp only [ren,sub,ih,jh]
  | lam b ih =>
    simp only [ren,sub,ih]
    have : up s ∘ liftR r = up (s ∘ r) := by funext i; cases i <;> rfl
    rw [this]

theorem ren_sub (t : Tm) (r : Nat → Nat) (s : Nat → Tm) :
    ren r (sub s t) = sub (ren r ∘ s) t := by
  induction t generalizing r s with
  | var => rfl
  | app _ _ ih jh => simp only [ren,sub,ih,jh]
  | lam b ih =>
    simp only [ren,sub,ih]
    have : ren (liftR r) ∘ up s = up (ren r ∘ s) := by
      funext i; cases i with
      | zero => rfl
      | succ i =>
        change ren (liftR r) (ren Nat.succ (s i)) = ren Nat.succ (ren r (s i))
        rw [ren_ren,ren_ren]; rfl
    rw [this]

theorem sub_sub (t : Tm) (s r : Nat → Tm) :
    sub s (sub r t) = sub (sub s ∘ r) t := by
  induction t generalizing r s with
  | var => rfl
  | app _ _ ih jh => simp only [sub,ih,jh]
  | lam b ih =>
    simp only [sub,ih]
    have : sub (up s) ∘ up r = up (sub s ∘ r) := by
      funext i; cases i with
      | zero => rfl
      | succ i =>
        change sub (up s) (ren Nat.succ (r i)) = ren Nat.succ (sub s (r i))
        rw [sub_ren,ren_sub]; rfl
    rw [this]

theorem identity (t : Tm) : sub var t = t := by
  induction t with
  | var => rfl
  | app _ _ ih jh => rw [sub,ih,jh]
  | lam b ih =>
    have : up var = var := by funext i; cases i <;> rfl
    rw [sub,this,ih]

theorem instantiate (b n : Tm) (s : Nat → Tm) :
    inst (sub (up s) b) n = sub (push n s) b := by
  unfold inst
  rw [sub_sub]
  have : sub (push n var) ∘ up s = push n s := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change sub (push n var) (ren Nat.succ (s i)) = s i
      rw [sub_ren]; exact identity _
  rw [this]

def Exposes (t : Tm) : Prop :=
  (∃ b, WH t (lam b)) ∨ (∃ i ts, WH t (apps (var i) ts))

/-- Demand weak-head convergence at an arrow *as well as* closure under application.
    A lambda already meets the first demand without inspecting its body. -/
def Real : Ty → Tm → Prop
  | .top, _ => True
  | .meet A B, t => Real A t ∧ Real B t
  | .arr A B, t => Exposes t ∧ ∀ n, Real A n → Real B (app t n)
  | .p _, t | .q _, t => Exposes t

theorem exposes_back (w : WH t u) (h : Exposes u) : Exposes t := by
  rcases h with ⟨b,g⟩|⟨i,ts,g⟩
  · exact .inl ⟨_,w.trans g⟩
  · exact .inr ⟨_,_,w.trans g⟩

theorem real_back (w : WH t u) (h : Real A u) : Real A t := by
  induction A generalizing t u with
  | top => trivial
  | q | p => exact exposes_back w h
  | meet _ _ ih jh => exact ⟨ih w h.1,jh w h.2⟩
  | arr _ _ _ ih => exact ⟨exposes_back w h.1,fun n hn => ih w.left (h.2 n hn)⟩

theorem neutral (i : Nat) (ts : List Tm) (A : Ty) : Real A (apps (var i) ts) := by
  have h : Exposes (apps (var i) ts) := .inr ⟨_,_,.refl⟩
  induction A generalizing ts with
  | top => trivial
  | p | q => exact h
  | meet _ _ ih jh => exact ⟨ih ts h,jh ts h⟩
  | arr _ _ _ ih =>
    refine ⟨h,?_⟩
    intro n _
    rw [← apps_single]
    exact ih _ (.inr ⟨_,_,.refl⟩)

theorem fundamental (h : Has Γ t A) (s : Nat → Tm)
    (v : ∀ (i : Nat) B, Γ[i]? = some B → Real B (s i)) : Real A (sub s t) := by
  induction h generalizing s with
  | var e => exact v _ _ e
  | @lam A Γ b B _ ih =>
    refine ⟨.inl ⟨_,.refl⟩,?_⟩
    intro n hn
    apply real_back WH.beta
    rw [instantiate]
    apply ih
    rintro (_|i) C e
    · simp at e; subst C; exact hn
    · exact v i C e
  | app _ _ ih jh => exact (ih s v).2 _ (jh s v)
  | intro _ _ ih jh => exact ⟨ih s v,jh s v⟩
  | fst _ ih => exact (ih s v).1
  | snd _ ih => exact (ih s v).2
  | top => trivial
  | perm => exact .inl ⟨_,.refl⟩

theorem realize (h : Has Γ t A) : Real A t := by
  have a := fundamental h var (fun i B _ => neutral i [] B)
  rwa [identity] at a

theorem exposes_q (h : Has Γ t (arrows xs (.q k))) : Exposes t := by
  cases xs with
  | nil => exact realize h
  | cons => exact (realize h).1

theorem exposes_p (h : Has Γ t (.p d)) : Exposes t := realize h

end Semantics
end HP
