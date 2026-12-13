import HP.Steps
import HP.Tree

namespace HP
open Tm

theorem Weak.beta_step (h : Weak t u) : Beta t u := by
  induction h with
  | beta => exact .beta
  | left _ ih => exact .left ih

theorem WH.steps (h : WH t u) : Steps t u := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .cons s.beta_step ih

theorem Head.steps (h : Head t l i ts) : Steps t (lams l (apps (.var i) ts)) := by
  induction h with
  | neu w => exact w.steps
  | lam w _ ih => exact w.steps.trans ih.lam

/-- Tatsuta's finite schemes with *arbitrary compatible* beta reduction. -/
def Scheme : Nat → Candidate
  | 0 => fun _ _ => True
  | d+1 => fun i t => ∃ l ts, Steps t (lams l (apps (.var (i+l)) ts)) ∧
    ∃ xs, List.Perm xs (List.range l) ∧ PairwiseRel (Scheme d) xs ts

def FullTest (d : Nat) (t : Tm) := ∃ b, Steps t (.lam b) ∧ Scheme d 0 b

/-- The node conditions using arbitrary head normal reducts. -/
def FullTree (t : Tm) := ∃ b, Steps t (.lam b) ∧
  ∃ R : Candidate, R 0 b ∧ ∀ j u, R j u →
    ∃ l ts, Steps u (lams l (apps (.var (j+l)) ts)) ∧
      ∃ xs, List.Perm xs (List.range l) ∧ PairwiseRel R xs ts

theorem PS.scheme (h : PS d i t) : Scheme d i t := by
  induction d generalizing i t with
  | zero => trivial
  | succ d ih =>
    obtain ⟨_,_,a,_,p,r⟩ := h
    exact ⟨_,_,a.steps,_,p,r.mono (fun _ _ g => ih g)⟩

theorem Test.full (h : Test d t) : FullTest d t := by
  obtain ⟨b,w,p⟩ := h
  exact ⟨b,w.steps,p.scheme⟩

theorem Hereditary.full (h : Hereditary t) : FullTree t := by
  obtain ⟨b,w,R,a,f⟩ := h
  refine ⟨b,w.steps,R,a,?_⟩
  intro j u x
  obtain ⟨_,_,g,_,p,r⟩ := f j u x
  exact ⟨_,_,g.steps,_,p,r⟩

theorem FullTree.test (h : FullTree t) (d : Nat) : FullTest d t := by
  obtain ⟨b,w,R,a,f⟩ := h
  refine ⟨b,w,?_⟩
  suffices ∀ i u, R i u → Scheme d i u from this _ _ a
  induction d with
  | zero => intros; trivial
  | succ d ih =>
    intro i u x
    obtain ⟨_,_,g,_,p,r⟩ := f i u x
    exact ⟨_,_,g,_,p,r.mono ih⟩

end HP
