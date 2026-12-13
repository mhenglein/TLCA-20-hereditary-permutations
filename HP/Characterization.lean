import HP.Build
import HP.Read
import HP.Examples

namespace HP

/-- Exact finite-depth theorem, with the empty declaration. -/
theorem depth_iff : Has [] t (.p d) ↔ Test (d+1) t :=
  ⟨soundness, fun h => completeness h.full⟩

theorem full_depth_iff : Has [] t (.p d) ↔ FullTest (d+1) t :=
  ⟨fun h => (soundness h).full, completeness⟩

/-- Head evaluation and arbitrary compatible beta reduction give the same tests. -/
theorem strategy_iff : FullTest (d+1) t ↔ Test (d+1) t :=
  full_depth_iff.symm.trans depth_iff

theorem Steps.tests (w : Steps t u) : Test (d+1) t ↔ Test (d+1) u :=
  depth_iff.symm.trans (w.typed.trans depth_iff)

theorem Steps.permutator (w : Steps t u) : Permutator t ↔ Permutator u :=
  forall_congr' (fun _ => w.tests)

/-- All terms, with closure understood on the observed tree (Tatsuta 2.3). -/
theorem characterization : Hereditary t ↔ ∀ d, Has [] t (.p d) :=
  hereditary_iff.trans (forall_congr' (fun _ => depth_iff.symm))

theorem full_tree_iff : FullTree t ↔ Hereditary t :=
  ⟨fun h => characterization.mpr (fun _ => completeness (h.test _)), Hereditary.full⟩

/-- The original TLCA question restricts the input syntax to closed terms. -/
def TLCA (t : Tm) := Closed t ∧ Hereditary t

theorem tlca_iff : TLCA t ↔ Closed t ∧ ∀ d, Has [] t (.p d) :=
  and_congr_right (fun _ => characterization)

theorem on_closed (h : Closed t) : TLCA t ↔ ∀ d, Has [] t (.p d) :=
  tlca_iff.trans (and_iff_right h)

theorem p_mono (h : Has [] t (.p d)) (le : i ≤ d) : Has [] t (.p i) :=
  depth_iff.mpr ((depth_iff.mp h).reduceDepth (Nat.succ_le_succ le))

theorem p_exact : Has [] (.lam (fault n)) (.p d) ↔ d+1 ≤ n :=
  depth_iff.trans (test_lam.trans fault_depth)

/-- A subfamily of the p tests suffices exactly when its depths are unbounded. -/
theorem subfamily_iff (S : Nat → Prop) :
    (∀ t, Closed t → ((∀ d, S d → Has [] t (.p d)) ↔ Hereditary t)) ↔ Cofinal S := by
  simp only [depth_iff]
  exact cofinal_tests S

theorem sparse_iff (f : Nat → Nat) (unbounded : ∀ d, ∃ n, d ≤ f n) :
    Hereditary t ↔ ∀ n, Has [] t (.p (f n)) := by
  rw [characterization]
  refine ⟨fun h n => h (f n),?_⟩
  intro h d
  obtain ⟨n,le⟩ := unbounded d
  exact p_mono (h n) le

/-- The family p_1, p_2, p_4, p_8, ... -/
def powers (n : Nat) := Ty.p (2^n - 1)

theorem powers_iff : Hereditary t ↔ ∀ n, Has [] t (powers n) := by
  apply sparse_iff
  intro d
  refine ⟨d,?_⟩
  suffices d < 2^d by omega
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

theorem swap_all : ∀ d, Has [] swapTerm (.p d) :=
  characterization.mp swap_finite.2.hereditary

theorem infinite_all : (∀ d, Has [] infiniteTerm (.p d)) ∧ ¬ FiniteHP infiniteTerm :=
  ⟨characterization.mp infinite_hereditary.2,infinite_not_finite⟩

theorem free_erasure : (∀ d, Has [] erased (.p d)) ∧ ¬ TLCA erased :=
  ⟨characterization.mp erased_example.2,fun h => erased_example.1 h.1⟩

end HP
