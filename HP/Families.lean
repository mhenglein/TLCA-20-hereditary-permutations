import HP.Limits

/-! Characterization of arbitrary families in Tatsuta's assignment system.
    We quantify over all closed terms and require every target, in the empty
    context. Only top-level intersection projections count as exposed markers. -/
namespace HP.Family
open Tm Ty

theorem heads (m i : Nat) (ts : List Tm) :
    Head (lams m (apps (var i) ts)) m i ts := by
  induction m with
  | zero => exact .neu .refl
  | succ m ih => exact .lam .refl ih

theorem height_wide (w : Nat) : Height 2 0 (wide w) := by
  have lem (xs : List Nat) : PairwiseRel (Height 1) xs (xs.map Tm.var) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (var_height x) ih
  refine ⟨w,_,?_,List.range w,.refl _,lem _⟩
  rw [Nat.zero_add]
  exact heads _ _ _

theorem scoped_wide (k w : Nat) : Scoped (k+1) (wide w) := by
  have sp (as : List Nat) (all : ∀ j ∈ as, j < w) :
      Scoped (k+1+w) (apps (var w) (as.map Tm.var)) := by
    induction as using snocInd with
    | nil => show w < k+1+w; omega
    | snoc as a ih =>
      rw [List.map_append,List.map_singleton,apps_single]
      have b := all a (by simp)
      exact ⟨ih (fun j m => all j (by simp [m])),by rw [Scoped]; omega⟩
  have ls (n i : Nat) (t : Tm) (p : Scoped (i+n) t) : Scoped i (lams n t) := by
    induction n generalizing i with
    | zero => exact p
    | succ n ih => exact ih (i+1) (by rw [show i+1+n = i+(n+1) by omega]; exact p)
  exact ls _ _ _ (sp _ (fun _ e => List.mem_range.mp e))

theorem scoped_chain (n : Nat) (h : ∀ k, Scoped (k+1) t) (k : Nat) :
    Scoped (k+1) (chain n t) := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih => exact ⟨by show 1 < k+1+1; omega, ih (k+1)⟩

theorem good (n w : Nat) :
    Closed (lam (chain n (wide w))) ∧ FiniteHP (lam (chain n (wide w))) := by
  refine ⟨scoped_chain n (fun k => scoped_wide k w) 0,_,n+2,WH.refl,?_⟩
  induction n with
  | zero => exact height_wide w
  | succ n ih => exact (unary_node (R := Height (n+2)) (head_unary _)).mpr ih

def bad (n : Nat) := lam (chain n endless)
theorem closed_bad (n : Nat) : Closed (bad n) :=
  scoped_chain n (fun _ => closed_endless.scoped _) 0

theorem chain_depth : PS d 0 (chain n endless) ↔ d ≤ n := by
  induction d generalizing n with
  | zero => exact iff_of_true trivial (Nat.zero_le _)
  | succ d ih =>
    cases n with
    | zero =>
      constructor
      · rintro ⟨_,_,g,_⟩
        exact (endless_no_head g).elim
      · exact fun z => (Nat.not_succ_le_zero _ z).elim
    | succ n =>
      exact (unary_node (R := PS d) (head_unary _)).trans
        (ih.trans Nat.succ_le_succ_iff.symm)

theorem bad_exact : Has [] (bad n) (.p d) ↔ d+1 ≤ n :=
  depth_iff.trans (test_lam.trans chain_depth)

theorem bad_fails (n : Nat) : ¬ Hereditary (bad n) := by
  intro h
  have := bad_exact.mp (characterization.mp h n)
  omega

def Common (A : Ty) := ∀ t, Closed t → FiniteHP t → Has [] t A

/-- A family need only type *finite* permutations for the lower bound.
    Each arrow can be tested on a different finite permutation. -/
theorem common_arrow (h : Common (.arr X Y)) (n : Nat) :
    Has [] (bad n) (.arr X Y) := by
  let N := weight (.arr X Y)
  obtain ⟨c,f⟩ := good n (N+1)
  have b := has_lam_arr (h _ c f)
  have g : Bound [X] 0 N := first (by unfold N; rw [weight]; omega)
  exact .lam (chain_transfer (Nat.lt_succ_self N) g (by unfold N; rw [weight]; omega) b)

theorem project (g : Proj path A B) (h : Has Γ t A) : Has Γ t B := by
  induction g with
  | nil => exact h
  | fst _ ih => exact ih (.fst h)
  | snd _ ih => exact ih (.snd h)

/-- An exact description of the behavior of all common types on the bad chain. -/
theorem common_exact (h : Common A) :
    Has [] (bad n) A ↔ ∀ d path, Proj path A (.p d) → d+1 ≤ n := by
  constructor
  · exact fun u _ _ p => bad_exact.mp (project p u)
  · intro small
    induction A with
    | top => exact .top
    | q k =>
      obtain ⟨c,f⟩ := good 0 0
      exact (has_lam_q (h _ c f)).elim
    | p d => exact bad_exact.mpr (small d [] .nil)
    | arr => exact common_arrow h _
    | meet X Y ih jh =>
      exact .intro (ih (fun t c f => .fst (h t c f)) (fun _ _ p => small _ _ (.fst p)))
        (jh (fun t c f => .snd (h t c f)) (fun _ _ p => small _ _ (.snd p)))

def Exposes (S : Ty → Prop) (d : Nat) :=
  ∃ A path, S A ∧ Proj path A (.p d)

def AcceptsAll (S : Ty → Prop) (t : Tm) := ∀ A, S A → Has [] t A

/-- Separating even the finite positive examples from all the bad chains
    requires unbounded exposed markers. -/
theorem necessary (finite : ∀ A, S A → Common A)
    (reject : ∀ n, ¬ AcceptsAll S (bad n)) : Cofinal (Exposes S) := by
  intro n
  apply Classical.byContradiction
  intro bounded
  apply reject n
  intro A a
  apply (common_exact (finite A a)).mpr
  intro d path g
  have : ¬ n ≤ d := fun le => bounded ⟨d,⟨A,path,a,g⟩,le⟩
  omega

/-- Exact criterion for arbitrary conjunctive target families, with no
    effectiveness assumption on the selection of types. -/
theorem family_iff (S : Ty → Prop) :
    (∀ t, Closed t → (AcceptsAll S t ↔ Hereditary t)) ↔
    (∀ t, Closed t → Hereditary t → AcceptsAll S t) ∧ Cofinal (Exposes S) := by
  constructor
  · intro h
    refine ⟨fun t c => (h t c).mpr, necessary ?_ ?_⟩
    · exact fun A a t c f => (h t c).mpr f.hereditary A a
    · exact fun n u => bad_fails n ((h _ (closed_bad n)).mp u)
  · rintro ⟨cover,unbounded⟩ t c
    refine ⟨?_,cover t c⟩
    intro h
    apply characterization.mpr
    intro d
    obtain ⟨e,⟨A,path,a,p⟩,le⟩ := unbounded d
    exact p_mono (project p (h A a)) le

end HP.Family
