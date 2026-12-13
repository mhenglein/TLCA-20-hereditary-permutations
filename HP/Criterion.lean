import HP.Enumerate

/-! A finite coverage test, parameterized by a checker on compact representatives.
    The implementation in HP.Decide supplies the checker and discharges its contract. -/
namespace HP.Decision
open Tm Family

def GoodCheck (check : Tm → Ty → Bool) :=
  ∀ {A u}, Allows true A → Compact (span A) 0 u →
    (check (lam u) A = true ↔ Has [] (lam u) A)

def probe (check : Tm → Ty → Bool) (A : Ty) : Option Tm :=
  walk (span A) 0 fun u => if check (lam u) A then none else some (lam u)

theorem probe_none (c : GoodCheck check) (s : Allows true A) :
    probe check A = none ↔ Common A := by
  rw [probe,(walk_ok _ _).pass,common_bounded s]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro g
  rw [← c s g]
  simp

theorem probe_some (c : GoodCheck check) (s : Allows true A)
    (e : probe check A = some t) :
    ∃ b, t = lam b ∧ Compact (span A) 0 b ∧ ¬ Has [] t A := by
  obtain ⟨b,g,h⟩ := (walk_ok _ _).hit _ _ e
  split at h
  · cases h
  · cases h
    exact ⟨b,rfl,g,fun v => by have := (c s g).mpr v; contradiction⟩

/-- Top-level intersections may also contain exposed markers of any depth. -/
def supported : Ty → Bool
  | .meet A B => supported A && supported B
  | .arr A B => permit true (.arr A B)
  | _ => true

theorem supported_of_allowed (s : Allows true A) : supported A = true := by
  induction A with
  | meet X Y ih jh => rw [allow_meet] at s; exact Bool.and_eq_true_iff.mpr ⟨ih s.1,jh s.2⟩
  | arr => exact s
  | _ => rfl

/-- Splitting first avoids a search at intersections and exposed markers. -/
def findFailure (check : Tm → Ty → Bool) : Ty → Option Tm
  | .meet A B => (findFailure check A).orElse fun _ => findFailure check B
  | .top | .p _ => none
  | .q _ => some (lam (var 0))
  | .arr A B => probe check (.arr A B)

def Counter (A : Ty) (t : Tm) := Closed t ∧ FiniteHP t ∧ ¬ Has [] t A

theorem meet_common : Common (.meet A B) ↔ Common A ∧ Common B :=
  ⟨fun g => ⟨fun _ e h => .fst (g _ e h),fun _ e h => .snd (g _ e h)⟩,
   fun g _ e h => .intro (g.1 _ e h) (g.2 _ e h)⟩

theorem find_none (c : GoodCheck check) (s : supported A = true) :
    findFailure check A = none ↔ Common A := by
  induction A with
  | top => exact iff_of_true rfl (fun _ _ _ => .top)
  | p d => exact iff_of_true rfl (fun _ _ h => characterization.mp h.hereditary d)
  | q =>
    exact iff_of_false (by simp [findFailure])
      (fun h => has_lam_q (h _ (show Closed (lam (var 0)) from Nat.zero_lt_succ _)
        ⟨_,1,.refl,var_height 0⟩))
  | arr X Y => exact probe_none c (A := .arr X Y) s
  | meet X Y ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp s
    rw [findFailure,alt_none,ih a,jh b,meet_common]

theorem find_some (c : GoodCheck check) (s : supported A = true)
    (e : findFailure check A = some t) : Counter A t := by
  induction A with
  | top | p => cases e
  | q =>
    cases e
    exact ⟨Nat.zero_lt_succ _,⟨_,1,.refl,var_height 0⟩,has_lam_q⟩
  | arr X Y =>
    obtain ⟨b,rfl,g,h⟩ := probe_some c (A := .arr X Y) s e
    exact ⟨g.closed,g.finite,h⟩
  | meet X Y ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp s
    rw [findFailure] at e
    rcases alt_hit e with e | e
    · obtain ⟨g,h,v⟩ := ih a e
      exact ⟨g,h,fun r => v (.fst r)⟩
    · obtain ⟨g,h,v⟩ := jh b e
      exact ⟨g,h,fun r => v (.snd r)⟩

end HP.Decision
