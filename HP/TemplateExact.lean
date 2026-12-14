import HP.Templates

/-! Decide both conditions for a family to characterize hereditary
permutations. When only exposure fails, compute a single closed
nonmember accepted at every instance. -/
namespace HP.Marker
open Family Decision Fixed

def Form.grows (d : Form) := d.coeffs.any (fun a => 0 < a)

theorem dot_zero (h : as.any (fun a : Nat => 0 < a) = false) (xs : Args) :
    dot as xs = 0 := by
  induction as generalizing xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.any_cons,Bool.or_eq_false_iff] at h
    have z : a = 0 := by simpa using h.1
    cases xs <;> simp [dot,z,ih h.2]

theorem dot_grows (h : as.any (fun a : Nat => 0 < a) = true) (b : as.length ≤ k) (n : Nat) :
    n ≤ dot as (List.replicate k n) := by
  induction as generalizing k with
  | nil => cases h
  | cons a as ih =>
    cases k with
    | zero => cases b
    | succ k =>
      rw [List.replicate_succ,dot]
      rcases Bool.or_eq_true_iff.mp h with l|r
      · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (of_decide_eq_true l)) (Nat.le_add_right ..)
      · exact Nat.le_trans (ih r (Nat.le_of_succ_le_succ b)) (Nat.le_add_left ..)

/-- Only intersections expose a marker. The ceiling counts positive
depths, one more than the index at which a constant marker is stored. -/
def Template.growing : Template → Bool
  | .p d => d.grows
  | .meet P Q => P.growing || Q.growing
  | _ => false

def Template.ceiling : Template → Nat
  | .p d => d.offset + 1
  | .meet P Q => max P.ceiling Q.ceiling
  | _ => 0

theorem Template.expose {P : Template} (g : P.growing = true) (l : P.arity ≤ k) (n : Nat) :
    ∃ d path, Proj path (P.eval (List.replicate k n)) (.p d) ∧ n ≤ d := by
  induction P with
  | p f =>
    exact ⟨_,[],.nil,Nat.le_trans (dot_grows g l n) (Nat.le_add_left ..)⟩
  | meet P Q a b =>
    rcases Bool.or_eq_true_iff.mp g with h|h
    · obtain ⟨d,path,p,e⟩ := a h (Nat.max_le.mp l).1
      exact ⟨d,_,.fst p,e⟩
    · obtain ⟨d,path,p,e⟩ := b h (Nat.max_le.mp l).2
      exact ⟨d,_,.snd p,e⟩
  | _ => cases g

theorem Template.bound {P : Template} (g : P.growing = false)
    (h : Proj path (P.eval xs) (.p d)) : d+1 ≤ P.ceiling := by
  induction P generalizing path with
  | p f =>
    rw [eval] at h
    cases h
    rw [ceiling,Form.eval,dot_zero g,Nat.add_zero]
    exact Nat.le_refl _
  | meet P Q a b =>
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp g
    rw [eval] at h
    cases h with
    | fst v => exact Nat.le_trans (a l v) (Nat.le_max_left ..)
    | snd v => exact Nat.le_trans (b r v) (Nat.le_max_right ..)
  | _ => rw [eval] at h; cases h

def growing (ps : List Template) := ps.any Template.growing
def ceiling (ps : List Template) := ps.foldr (fun p r => max p.ceiling r) 0

theorem ceiling_le {P : Template} (h : P ∈ ps) : P.ceiling ≤ ceiling ps := by
  induction ps with
  | nil => cases h
  | cons Q qs ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih e) (Nat.le_max_right ..)

theorem exposure_bound (g : growing ps = false) (h : Exposes (Member ps) d) :
    d+1 ≤ ceiling ps := by
  obtain ⟨_,_,⟨P,e,xs,_,rfl⟩,v⟩ := h
  have b : P.growing = false := Bool.eq_false_iff.mpr (List.any_eq_false.mp g P e)
  exact Nat.le_trans (P.bound b v) (ceiling_le e)

theorem growing_iff : growing ps = true ↔ Cofinal (Exposes (Member ps)) := by
  constructor
  · intro h n
    obtain ⟨P,m,g⟩ := List.any_eq_true.mp h
    obtain ⟨d,path,v,b⟩ := P.expose g (Nat.le_refl _) n
    exact ⟨d,⟨_,path,⟨P,m,_,List.length_replicate,rfl⟩,v⟩,b⟩
  · intro h
    cases g : growing ps with
    | true => rfl
    | false =>
      obtain ⟨d,e,b⟩ := h (ceiling ps)
      exact (Nat.not_succ_le_self d (Nat.le_trans (exposure_bound g e) b)).elim

theorem accepts_bad (h : Covered ps) (g : growing ps = false) :
    AcceptsAll (Member ps) (bad (ceiling ps)) := by
  intro A m
  exact (common_exact (Coverage.common_iff.mpr (h A m))).mpr
    fun _ _ e => exposure_bound g ⟨_,_,m,e⟩

inductive Result where
  | missed (w : Failure)
  | extra (n : Nat)
  | exact
  deriving DecidableEq, Repr

def classify (ps : List Template) : Result :=
  match failure ps with
  | some w => .missed w
  | none => if growing ps then .exact else .extra (ceiling ps)

theorem missed_iff : classify ps = .missed w ↔ failure ps = some w := by
  unfold classify
  cases failure ps <;> cases growing ps <;> simp

theorem extra_some (h : classify ps = .extra n) :
    Covered ps ∧ Closed (bad n) ∧ ¬Hereditary (bad n) ∧ AcceptsAll (Member ps) (bad n) := by
  unfold classify at h
  cases e : failure ps with
  | some w => rw [e] at h; cases h
  | none =>
    rw [e] at h
    cases g : growing ps with
    | true => rw [g] at h; cases h
    | false =>
      rw [g] at h
      cases h
      have c := failure_iff.mp e
      exact ⟨c,closed_bad _,bad_fails _,accepts_bad c g⟩

theorem exact_tests : classify ps = .exact ↔ failure ps = none ∧ growing ps = true := by
  unfold classify
  cases failure ps <;> cases growing ps <;> simp

theorem exact_iff : classify ps = .exact ↔
    ∀ t, Closed t → (AcceptsAll (Member ps) t ↔ Hereditary t) := by
  constructor
  · intro h t c
    have p := exact_tests.mp h
    refine ⟨?_,fun v A m => failure_iff.mp p.1 A m t c v⟩
    intro a
    apply characterization.mpr
    intro d
    obtain ⟨j,⟨A,_,m,e⟩,l⟩ := growing_iff.mp p.2 d
    exact p_mono (project e (a A m)) l
  · intro h
    have c : Covered ps := fun A m t z v => (h t z).mpr v A m
    rw [classify,failure_iff.mpr c]
    cases g : growing ps with
    | true => rfl
    | false => exact (bad_fails _ ((h _ (closed_bad _)).mp (accepts_bad c g))).elim

def decideExact (ps : List Template) :
    Decidable (∀ t, Closed t → (AcceptsAll (Member ps) t ↔ Hereditary t)) :=
  decidable_of_iff (classify ps = .exact) exact_iff

end HP.Marker
