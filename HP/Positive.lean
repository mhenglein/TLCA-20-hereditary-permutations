import HP.Ignore
/-! Verified coverage for positive intersections with unrestricted markers.
    Combine the two polarity conditions independently at exposed meets. -/
namespace HP.Uniform
open Tm Ty Decision Fixed Family

theorem compact_normal (a : Compact n i u) : Normal u := by
  induction n generalizing i u with
  | zero =>
    change u = var i at a
    subst u
    trivial
  | succ n ih =>
    rw [Compact] at a
    rcases a with rfl|⟨_,_,_,_,_,c,rfl⟩
    · exact normal_lams _ (normal_apps
        ((leaves (n := n) _).mono fun _ _ h => ih h) trivial trivial)
    · exact normal_lams _ (normal_apps (c.mono fun _ _ h => ih h) trivial trivial)

theorem sufficient (s : Demand A) (b : span A ≤ n)
    (h : ∀ t, Compact n 0 t → Has [] (lam t) A) : Common A := by
  induction A with
  | top => exact fun _ _ _ => .top
  | p d => exact fun _ _ f => characterization.mp f.hereditary d
  | q => exact (has_lam_q (h _ (leaf _))).elim
  | meet X Y ih jh =>
    obtain ⟨a,c⟩ := demand_meet.mp s
    rw [span] at b
    exact meet_common.mpr ⟨ih a (by omega) (fun _ k => .fst (h _ k)),
      jh c (by omega) (fun _ k => .snd (h _ k))⟩
  | arr X Y =>
    intro t _ f
    obtain ⟨w,d,u,g,r⟩ := finite_normal f
    obtain ⟨a,c⟩ := demand_arr.mp s
    rw [span] at b
    apply r.typed.mpr
    apply Has.lam
    exact expand n ⟨X,rfl,a,by omega⟩ c (by omega)
      (fun _ k => has_lam_arr (h _ k)) g

/-- The width is bounded even for deep markers if intersections are positive.
    This statement concerns universal coverage, not agreement on each tree. -/
theorem positive_width (s : Demand A) :
    (∀ t, Closed t → Hereditary t → Has [] t A) ↔
    ∀ u, Compact (span A) 0 u → Has [] (lam u) A :=
  Coverage.common_iff.symm.trans
    ⟨fun h _ g => h _ g.closed g.finite, sufficient s (Nat.le_refl _)⟩

def scan (A : Ty) : Option Tm :=
  walk (span A) 0 fun t => if test (lam t) A then none else some (lam t)

theorem scan_none (s : Demand A) : scan A = none ↔ Common A := by
  rw [scan,(walk_ok _ _).pass,Coverage.common_iff,positive_width s]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro a
  rw [← test_iff (t := lam t) (compact_normal (u := t) a)]
  simp

theorem scan_some (h : scan A = some t) : Counter A t := by
  obtain ⟨u,a,e⟩ := (walk_ok _ _).hit _ _ h
  split at e
  · cases e
  · rename_i bad
    cases e
    exact ⟨a.closed,a.finite,fun g => bad ((test_iff (t := lam u) (compact_normal (u := u) a)).mpr g)⟩

def ignores : Ty → Bool
  | .arr X Y => ignoreArgs (parts X) Y
  | _ => false

theorem ignores_ok (h : ignores A = true) : Common A := by
  cases A with
  | arr => exact arbitrary_common (arbitrary_iff.mp h)
  | _ => cases h

/-- At each exposed conjunct choose either polarity test or establish
    that success does not depend on the arguments. -/
def available : Ty → Bool
  | .meet X Y => available X && available Y
  | A => supported A || positive true A || ignores A

def finish (A : Ty) : Answer :=
  match scan A with
  | none => .yes
  | some t => .no t

/-- Keep earlier short cuts. Use n only for an unresolved conjunct
    that satisfies neither sufficient polarity condition. -/
def fallback (A : Ty) (n : Nat) : Answer :=
  if positive true A then finish A else investigate A n

def single (A : Ty) (n : Nat) : Answer :=
  if ignores A then .yes
  else match solve A with
    | .unsupported => fallback A n
    | a => a

def resolve (n : Nat) : Ty → Answer
  | .meet X Y => combine (resolve n X) (resolve n Y)
  | A => single A n

theorem fallback_ok (A : Ty) (n : Nat) : Correct A (fallback A n) := by
  unfold fallback
  split
  · rename_i s
    unfold finish
    cases h : scan A with
    | none => exact (scan_none s).mp h
    | some t => exact scan_some h
  · exact investigate_ok _ _

theorem single_ok (A : Ty) (n : Nat) : Correct A (single A n) := by
  have g := solve_correct A
  unfold single
  split
  · exact ignores_ok (by assumption)
  · cases e : solve A with
    | unsupported => exact fallback_ok _ _
    | yes | no => rw [e] at g; exact g

theorem resolve_ok (A : Ty) (n : Nat) : Correct A (resolve n A) := by
  induction A with
  | meet X Y ih jh => exact combine_ok ih jh
  | _ => exact single_ok _ _

theorem single_decided (s : (supported A || positive true A || ignores A) = true) (n : Nat) :
    single A n ≠ .unsupported := by
  unfold single
  split
  · intro h; cases h
  · rename_i z
    have ok := (Bool.or_eq_true_iff.mp s).resolve_right z
    cases e : solve A with
    | yes | no => intro h; cases h
    | unsupported =>
      have q := solve_correct A
      rw [e] at q
      change supported A = false at q
      rw [q,Bool.false_or] at ok
      change fallback A n ≠ .unsupported
      rw [fallback,if_pos ok,finish]
      cases scan A <;> intro h <;> cases h

theorem no_miss (a : available A = true) (n : Nat) : resolve n A ≠ .unsupported := by
  induction A with
  | meet X Y ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    specialize ih l
    specialize jh r
    rw [resolve]
    cases u : resolve n X <;> cases v : resolve n Y <;> simp_all [combine]
  | _ => exact single_decided a n

theorem resolve_no (h : resolve n A = .no t) : Counter A t := by
  have g := resolve_ok A n
  rw [h] at g
  exact g

theorem resolve_yes (h : resolve n A = .yes) :
    ∀ t, Closed t → Hereditary t → Has [] t A := by
  have g := resolve_ok A n
  rw [h] at g
  exact Coverage.common_iff.mp g

theorem resolve_iff (s : available A = true) :
    resolve n A = .yes ↔ ∀ t, Closed t → Hereditary t → Has [] t A := by
  refine ⟨resolve_yes,fun all => ?_⟩
  cases e : resolve n A with
  | yes => rfl
  | unsupported => exact (no_miss s n e).elim
  | no t =>
    obtain ⟨c,f,b⟩ := resolve_no e
    exact (b (all _ c f.hereditary)).elim

def decideAvailable (A : Ty) (s : available A = true) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (resolve 0 A = .yes) (resolve_iff s)

end HP.Uniform
