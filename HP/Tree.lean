import HP.Head
import HP.Lists

namespace HP
open Tm

abbrev Candidate := Nat → Tm → Prop

/-- One observable Böhm node. Indices count outwards, starting at zero.
    The expected head moves out by l. Its children use the l new binders once each. -/
def Node (R : Candidate) (i : Nat) (t : Tm) : Prop :=
  ∃ l ts, Head t l (i+l) ts ∧
    ∃ xs, List.Perm xs (List.range l) ∧ PairwiseRel R xs ts

/-- Greatest post-fixed point of the node condition. There is no height bound. -/
def Tree (i : Nat) (t : Tm) : Prop :=
  ∃ R : Candidate, R i t ∧ ∀ j u, R j u → Node R j u

/-- The distinguished first lambda is outside the binders permuted at the root. -/
def Hereditary (t : Tm) : Prop := ∃ b, WH t (lam b) ∧ Tree 0 b

def Height : Nat → Candidate
  | 0 => fun _ _ => False
  | n+1 => Node (Height n)

def FiniteHP (t : Tm) : Prop := ∃ b n, WH t (lam b) ∧ Height n 0 b

theorem Node.mono {R S : Candidate} (h : Node R i t)
    (f : ∀ j u, R j u → S j u) : Node S i t := by
  obtain ⟨l, ts, head, xs, p, a⟩ := h
  exact ⟨l, ts, head, xs, p, a.mono f⟩

theorem PS.down (h : PS (d+1) i t) : PS d i t := by
  induction d generalizing i t with
  | zero => trivial
  | succ d ih => exact Node.mono h (fun _ _ a => ih a)

theorem PS.reduceDepth (h : PS n i t) (le : m ≤ n) : PS m i t := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem PS.determined (h : PS (m+1) i t) (g : PS (n+1) j t) : i = j := by
  obtain ⟨_, _, a, _⟩ := h
  obtain ⟨_, _, b, _⟩ := g
  obtain ⟨rfl, e, _⟩ := a.unique b
  exact Nat.add_right_cancel e

theorem PS.labels (h : PairwiseRel (PS (m+1)) xs ts)
    (g : PairwiseRel (PS (n+1)) ys ts) : xs = ys := by
  induction h generalizing ys with
  | nil => cases g; rfl
  | cons a _ ih =>
    cases g with
    | cons b bs => rw [a.determined b, ih bs]

theorem PairwiseRel.all_depth (h : ∀ n, PairwiseRel (PS (n+1)) xs ts) :
    PairwiseRel (fun j u => ∀ n, PS (n+1) j u) xs ts := by
  induction xs generalizing ts with
  | nil => have z := h 0; cases z; exact .nil
  | cons x xs ih =>
    cases ts with
    | nil => cases h 0
    | cons t ts =>
      constructor
      · intro n; cases h n with | cons a _ => exact a
      · apply ih; intro n; cases h n with | cons _ b => exact b

theorem tree_iff : Tree i t ↔ ∀ d, PS (d+1) i t := by
  constructor
  · rintro ⟨R, ht, step⟩ d
    suffices ∀ n j u, R j u → PS n j u from this (d+1) _ _ ht
    intro n
    induction n with
    | zero => intros; trivial
    | succ n ih => exact fun j u h => (step j u h).mono ih
  · intro ht
    refine ⟨fun j u => ∀ n, PS (n+1) j u, ht, ?_⟩
    intro j u h
    obtain ⟨l, ts, a, xs, p, r⟩ := h 1
    refine ⟨l, ts, a, xs, p, PairwiseRel.all_depth ?_⟩
    intro n
    obtain ⟨_, _, b, ys, _, s⟩ := h (n+1)
    obtain ⟨rfl, _, rfl⟩ := a.unique b
    rw [PS.labels r s]
    exact s

theorem hereditary_iff : Hereditary t ↔ Permutator t := by
  constructor
  · rintro ⟨b, w, h⟩ d
    exact ⟨b, w, tree_iff.mp h d⟩
  · intro h
    obtain ⟨b, w, _⟩ := h 0
    refine ⟨b, w, tree_iff.mpr ?_⟩
    intro d
    obtain ⟨c, v, a⟩ := h d
    rw [w.lam_unique v]
    exact a

theorem FiniteHP.hereditary (h : FiniteHP t) : Hereditary t := by
  obtain ⟨b,n,w,g⟩ := h
  refine ⟨b,w,fun i u => ∃ k, Height k i u, ⟨n,g⟩, ?_⟩
  rintro i u ⟨_|k, a⟩
  · contradiction
  · exact Node.mono a (fun _ _ x => ⟨k,x⟩)

theorem Test.reduceDepth (h : Test n t) (le : m ≤ n) : Test m t := by
  obtain ⟨b,w,p⟩ := h
  exact ⟨b, w, p.reduceDepth le⟩

end HP
