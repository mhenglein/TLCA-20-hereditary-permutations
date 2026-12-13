import HP.Stream
import HP.Characterization

namespace HP
open Tm HP.Stream

def TotalOn (v x : Tm) : Prop :=
  ∀ k, ∃ b, Steps (run v x (numeral k)) (flag b)

def Accepts (v x : Tm) : Prop :=
  ∃ k, Steps (run v x (numeral k)) (flag true)

theorem Stream.miss_test (h : Closed v) (g : Closed x)
    (a : Steps (run v x (numeral k)) (flag false)) :
    Test (d+1) (stage v x k) ↔ Test d (stage v x (k+1)) := by
  rw [Steps.tests (miss h g a),test_lam]
  exact (unary_node (R := PS d) (head_unary _)).trans test_lam.symm

theorem Stream.no_hit (h : Closed v) (g : Closed x)
    (a : Steps (run v x (numeral k)) (flag true)) :
    ¬ Test (d+1) (stage v x k) := by
  rw [Steps.tests (hit h g a),test_lam,fault_depth]
  omega

/-- A depth-d observation is exactly the absence of a successful
    certificate in the next d checks. -/
theorem Stream.prefix_iff (h : Closed v) (g : Closed x) (c : TotalOn v x) (k d : Nat) :
    Test d (stage v x k) ↔
      ∀ i, k ≤ i → i < k+d → ¬ Steps (run v x (numeral i)) (flag true) := by
  induction d generalizing k with
  | zero =>
    exact iff_of_true (test_lam.mpr trivial) (by intros; omega)
  | succ d ih =>
    constructor
    · intro a i le lt
      by_cases e : k = i
      · subst i; exact fun hit => no_hit h g hit a
      · obtain ⟨_|_,b⟩ := c k
        · exact (ih (k+1)).mp ((miss_test h g b).mp a) i (by omega) (by omega)
        · exact (no_hit h g b a).elim
    · intro f
      obtain ⟨_|_,b⟩ := c k
      · exact (miss_test h g b).mpr ((ih (k+1)).mpr
          (fun i a l => f i (by omega) (by omega)))
      · exact (f k (by omega) (by omega) b).elim

theorem Stream.complement (h : Closed v) (g : Closed x) (c : TotalOn v x) :
    Permutator (stage v x 0) ↔ ¬ Accepts v x := by
  constructor
  · rintro p ⟨k,w⟩
    exact (prefix_iff h g c 0 (k+1)).mp (p k) k (Nat.zero_le _) (by omega) w
  · intro n d
    exact (prefix_iff h g c 0 (d+1)).mpr (fun i _ _ a => n ⟨i,a⟩)

end HP
