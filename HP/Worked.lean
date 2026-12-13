import HP.Characterization

namespace HP
open Tm Ty

private theorem tag_link (j : Nat) : Rel 1 (.q j) (.q j) :=
  Rel.next (xs := []) (ys := []) (k := j) (by simp) (by simp [Separate]) .nil

def swapInput := arrows [.q 2,.q 1] (.q 0)
def swapOutput := arrows [.q 1,.q 2] (.q 0)

theorem swap_link : Rel 2 swapInput swapOutput := by
  let X : Link := (.q 1,.q 1)
  let Y : Link := (.q 2,.q 2)
  refine Rel.next (xs := [X,Y]) (ys := [Y,X]) (k := 0) ?_ ?_ (.swap _ _ _)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact tag_link _
  · simp [Separate,X,Y,tagsOf,Ty.tags,List.pairwise_cons]

/-- An explicit proof of the second test. The derivation uses only the
    permutation rule, two abstractions, two applications and three lookups. -/
theorem swap_at_two : Has [] swapTerm (.p 1) :=
  .perm swap_link (.lam (.lam (.app (.app (.var (A := swapInput) rfl)
    (.var (A := .q 2) rfl)) (.var (A := .q 1) rfl))))

def duplicate := lam (lam (lam (app (app (var 2) (var 1)) (var 1))))

theorem duplicate_tests : Has [] duplicate (.p 0) ∧ ¬ Has [] duplicate (.p 1) := by
  let b := lam (lam (app (app (var 2) (var 1)) (var 1)))
  have h : Head b 2 2 [var 1,var 1] := .lam .refl (.lam .refl (.neu .refl))
  constructor
  · exact depth_iff.mpr (test_lam.mpr
      ⟨2,_,h,[0,1],List.Perm.refl _,.cons trivial (.cons trivial .nil)⟩)
  · intro bad
    obtain ⟨l,ts,a,is,p,g⟩ := test_lam.mp (depth_iff.mp bad)
    obtain ⟨rfl,_,rfl⟩ := h.unique a
    have actual : PairwiseRel (PS 1) [1,1] [var 1,var 1] :=
      .cons ⟨0,[],.neu .refl,[],.nil,.nil⟩ (.cons ⟨0,[],.neu .refl,[],.nil,.nil⟩ .nil)
    have e := PS.labels g actual
    rw [e] at p
    have : 0 ∈ [1,1] := p.mem_iff.mpr (by simp)
    simp at this

def self := lam (app (var 0) (var 0))
def diverge := app self self

theorem diverge_stuck (w : WH diverge t) : t = diverge := by
  have loop : Weak diverge diverge := .beta
  generalize e : diverge = u at w
  induction w with
  | refl => rfl
  | step h _ ih =>
    subst_vars
    exact (ih (loop.unique h)).trans (loop.unique h).symm

theorem no_head_diverge (h : Head diverge l i ts) : False := by
  cases h with
  | lam w _ => cases diverge_stuck w
  | neu w =>
    have e := diverge_stuck w
    have loop : Weak diverge diverge := .beta
    rw [← e] at loop
    exact (neu_stop _ _).1 _ loop

theorem bottom_tests :
    Has [] (.lam (unary diverge)) (.p 0) ∧ ¬ Has [] (.lam (unary diverge)) (.p 1) := by
  simp only [depth_iff,test_lam]
  constructor
  · exact (unary_node (R := PS 0) (head_unary _)).mpr trivial
  · intro bad
    obtain ⟨_,_,a,_⟩ := (unary_node (R := PS 1) (head_unary _)).mp bad
    exact no_head_diverge a

theorem erased_divergence : TLCA (app (lam (lam (var 0))) diverge) := by
  refine ⟨by simp [Closed,Scoped,diverge,self],?_⟩
  exact FiniteHP.hereditary ⟨_,1,WH.beta,var_height 0⟩

end HP
