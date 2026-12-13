import HP.Search

namespace HP
open Tm HP.Stream

/-! Closed programs for combining and inspecting fields of a certificate. -/
namespace Circuit

def pair := lam (lam (lam (run (var 0) (var 2) (var 1))))
def pack (a b : Tm) := run pair a b
def both (x y : Tm) := run x y (flag false)

theorem pc : Closed pair := by simp [pair,run,Closed,Scoped]
theorem fc (b : Bool) : Closed (flag b) := by cases b <;> simp [flag,Closed,Scoped]
theorem packed (a : Closed x) (b : Closed y) : Closed (pack x y) := (pc.app a).app b

theorem unpack (a : Closed x) (b : Closed y) (u : Tm) :
    Steps (app (pack x y) u) (run u x y) := by
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  simp only [inst,sub,ren,up,push_zero,push_succ,run,a.ren_eq]
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,a.sub_eq,b.ren_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,a.sub_eq,b.sub_eq]
  exact .refl

theorem fst (a : Closed x) (b : Closed y) :
    Steps (app (pack x y) (flag true)) x := by
  apply Steps.trans (unpack a b _)
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,a.ren_eq]
  apply Steps.trans Steps.beta
  rw [inst,a.sub_eq]; exact .refl

theorem snd (a : Closed x) (b : Closed y) :
    Steps (app (pack x y) (flag false)) y :=
  (unpack a b _).trans (Steps.trans (Steps.left Steps.beta) Steps.beta)

theorem bool_and (a b : Bool) : Steps (both (flag a) (flag b)) (flag (a && b)) := by
  cases a <;> cases b <;> exact Steps.trans (Steps.left Steps.beta) Steps.beta

variable {α : Type} {L R f g : α → Tm}

/-- Pointwise operations below construct one finite binary lambda program. -/
def Computes (L R f : α → Tm) : Prop :=
  ∃ u, Closed u ∧ ∀ a, Steps (run u (L a) (R a)) (f a)

theorem const (h : Closed c) : Computes L R (fun _ => c) := by
  refine ⟨lam (lam c),h.scoped 2,?_⟩
  intro a
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,h.sub_eq]
  apply Steps.trans Steps.beta
  rw [inst,h.sub_eq]; exact .refl

theorem left (l : ∀ a, Closed (L a)) : Computes L R L := by
  refine ⟨flag true,fc _,?_⟩
  intro a
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,(l a).ren_eq]
  apply Steps.trans Steps.beta
  rw [inst,(l a).sub_eq]; exact .refl

theorem right : Computes L R R :=
  ⟨flag false,fc _,fun _ => Steps.trans (Steps.left Steps.beta) Steps.beta⟩

theorem Computes.use (u : Computes L R f) (v : Computes L R g) (l : ∀ a, Closed (L a)) :
    Computes L R (fun a => app (f a) (g a)) := by
  obtain ⟨m,hm,p⟩ := u
  obtain ⟨n,hn,q⟩ := v
  refine ⟨lam (lam (app (run m (var 1) (var 0)) (run n (var 1) (var 0)))),?_,?_⟩
  · simp [Closed,run,Scoped,hm.scoped,hn.scoped]
  intro a
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,run,up,push_zero,push_succ,hm.sub_eq,hn.sub_eq,(l a).ren_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,hm.sub_eq,hn.sub_eq,(l a).sub_eq]
  exact (p a).app (q a)

theorem Computes.thenSteps (h : Computes L R f) (w : ∀ a, Steps (f a) (g a)) :
    Computes L R g := by
  obtain ⟨m,c,u⟩ := h
  exact ⟨m,c,fun a => (u a).trans (w a)⟩

theorem Computes.mk (u : Computes L R f) (v : Computes L R g) (l : ∀ a, Closed (L a)) :
    Computes L R (fun a => pack (f a) (g a)) :=
  ((const pc).use u l).use v l

theorem Computes.first (u : Computes L R (fun a => pack (f a) (g a)))
    (l : ∀ a, Closed (L a)) (h : ∀ a, Closed (f a)) (k : ∀ a, Closed (g a)) :
    Computes L R f :=
  (u.use (const (fc true)) l).thenSteps (fun a => fst (h a) (k a))

theorem Computes.second (u : Computes L R (fun a => pack (f a) (g a)))
    (l : ∀ a, Closed (L a)) (h : ∀ a, Closed (f a)) (k : ∀ a, Closed (g a)) :
    Computes L R g :=
  (u.use (const (fc false)) l).thenSteps (fun a => snd (h a) (k a))

theorem Computes.and {A B : α → Bool} (u : Computes L R (fun a => flag (A a)))
    (v : Computes L R (fun a => flag (B a))) (l : ∀ a, Closed (L a)) :
    Computes L R (fun a => flag (A a && B a)) :=
  ((u.use v l).use (const (fc false)) l).thenSteps (fun _ => bool_and _ _)

end Circuit
end HP
