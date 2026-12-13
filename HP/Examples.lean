import HP.Tree

namespace HP
open Tm

def unary (t : Tm) := lam (app (var 1) t)

theorem singleton_labels (p : List.Perm is (List.range 1)) : is = [0] := by
  have h := p.length_eq
  change is.length = 1 at h
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  have hx := p.mem_iff.mp (show x ∈ [x] by simp)
  simp at hx
  subst x; rfl

theorem unary_node (head : Head t 1 1 [u]) : Node R 0 t ↔ R 0 u := by
  constructor
  · rintro ⟨l,ts,h,is,p,r⟩
    obtain ⟨rfl,_,rfl⟩ := head.unique h
    have e := singleton_labels p
    subst is
    cases r with
    | cons a _ => exact a
  · intro h
    exact ⟨1,[u],head,[0],List.Perm.refl _,.cons h .nil⟩

theorem head_unary (t : Tm) : Head (unary t) 1 1 [t] := .lam .refl (.neu .refl)

theorem test_lam : Test d (.lam b) ↔ PS d 0 b := by
  constructor
  · rintro ⟨c,w,g⟩
    cases WH.lam_unique .refl w
    exact g
  · exact fun g => ⟨_,.refl,g⟩

/-- The last node binds its own head instead of using its parent's variable. -/
def fault : Nat → Tm
  | 0 => lam (var 0)
  | n+1 => unary (fault n)

theorem fault_depth : PS d 0 (fault n) ↔ d ≤ n := by
  induction d generalizing n with
  | zero => exact iff_of_true trivial (Nat.zero_le _)
  | succ d ih =>
    cases n with
    | zero =>
      have head : Head (fault 0) 1 0 [] := .lam .refl (.neu .refl)
      constructor
      · rintro ⟨l,ts,h,_⟩
        obtain ⟨rfl,e,_⟩ := head.unique h
        contradiction
      · exact fun h => (Nat.not_succ_le_zero d h).elim
    | succ n =>
      exact (unary_node (R := PS d) (head_unary (fault n))).trans
        (ih.trans Nat.succ_le_succ_iff.symm)

theorem fault_scoped (n k : Nat) : Scoped (k+1) (fault n) := by
  induction n generalizing k with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact ⟨by show 1 < k+1+1; omega,ih _⟩

theorem fault_closed (n : Nat) : Closed (lam (fault n)) := fault_scoped n 0

def Cofinal (S : Nat → Prop) : Prop := ∀ n, ∃ d, S d ∧ n ≤ d

theorem cofinal_tests (S : Nat → Prop) :
    (∀ t, Closed t → ((∀ d, S d → Test (d+1) t) ↔ Hereditary t)) ↔ Cofinal S := by
  constructor
  · intro exactness n
    apply Classical.byContradiction; intro absent
    have tests : ∀ d, S d → Test (d+1) (lam (fault n)) := by
      intro d hd
      have : ¬ n ≤ d := fun le => absent ⟨d,hd,le⟩
      exact test_lam.mpr (fault_depth.mpr (by omega))
    have g := (exactness _ (fault_closed n)).mp tests
    have := fault_depth.mp (test_lam.mp (hereditary_iff.mp g n))
    omega
  · intro co t _
    rw [hereditary_iff]
    constructor
    · intro h n
      obtain ⟨d,hd,le⟩ := co n
      exact (h d hd).reduceDepth (Nat.succ_le_succ le)
    · exact fun h d _ => h d

/-- The transposition λzxy. z y x. -/
def swapTerm := lam (lam (lam (app (app (var 2) (var 0)) (var 1))))

theorem var_height (i : Nat) : Height 1 i (.var i) :=
  ⟨0,[],.neu .refl,[],.nil,.nil⟩

theorem swap_finite : Closed swapTerm ∧ FiniteHP swapTerm := by
  refine ⟨by simp [Closed,swapTerm,Scoped],_,2,.refl,2,[.var 0,.var 1],?_,[0,1],List.Perm.refl _,?_⟩
  · exact .lam .refl (.lam .refl (.neu .refl))
  · exact .cons (var_height _) (.cons (var_height _) .nil)

/-- Self-application yields a single new link at every unfolding. -/
def seed := lam (lam (lam (app (var 1) (app (app (var 2) (var 2)) (var 0)))))
def loopBody := app (app seed seed) (var 0)
def infiniteTerm := lam loopBody

theorem loop_head : Head loopBody 1 1 [loopBody] :=
  .lam (WH.trans (WH.left WH.beta) WH.beta) (.neu .refl)

theorem infinite_hereditary : Closed infiniteTerm ∧ Hereditary infiniteTerm := by
  refine ⟨by simp [Closed,infiniteTerm,loopBody,seed,Scoped],loopBody,.refl,fun i t => i = 0 ∧ t = loopBody,⟨rfl,rfl⟩,?_⟩
  rintro i u ⟨rfl,rfl⟩
  exact (unary_node loop_head).mpr ⟨rfl,rfl⟩

theorem infinite_not_finite : ¬ FiniteHP infiniteTerm := by
  rintro ⟨b,n,w,h⟩
  have e : loopBody = b := WH.lam_unique (t := infiniteTerm) .refl w
  subst b
  clear w
  induction n with
  | zero => contradiction
  | succ n ih => exact ih ((unary_node (R := Height n) loop_head).mp h)

/-- A free argument disappears under beta reduction. -/
def erased := app (lam (lam (var 0))) (var 0)
theorem erased_example : ¬ Closed erased ∧ Hereditary erased := by
  refine ⟨?_, FiniteHP.hereditary ⟨_,1,WH.beta,var_height 0⟩⟩
  simp [erased,Closed,Scoped]

end HP
