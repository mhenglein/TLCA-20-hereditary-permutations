import HP.Positive

/-! One entry point, complete for negative answers as the width budget grows. -/
namespace HP.Uniform
open Ty Tm Decision Fixed Family

theorem single_hit (h : search A n = some t) : ∃ u, single A n = .no u := by
  have m : single A n ≠ .unsupported := by
    unfold single
    split
    · intro e; cases e
    · cases z : solve A with
      | yes | no => intro e; cases e
      | unsupported =>
        change fallback A n ≠ .unsupported
        unfold fallback
        split
        · unfold finish
          cases scan A <;> intro e <;> cases e
        · simp [investigate,z,h]
  have q := single_ok A n
  cases z : single A n with
  | yes =>
    rw [z] at q
    obtain ⟨c,f,g⟩ := (search_some h).1
    exact (g (q t c f)).elim
  | no u => exact ⟨u,rfl⟩
  | unsupported => exact (m z).elim

theorem catch_normal (g : Normal t) (a : Hereditary t) (b : ¬ Has [] t A) :
    ∃ n u, resolve n A = .no u := by
  induction A with
  | meet X Y ih jh =>
    cases decideFixed t X g with
    | isFalse x =>
      obtain ⟨n,u,h⟩ := ih x
      exact ⟨n,u,by rw [resolve,h]; rfl⟩
    | isTrue x =>
      obtain ⟨n,u,h⟩ := jh fun y => b (.intro x y)
      refine ⟨n,?_⟩
      rw [resolve,h]
      cases resolve n X <;> exact ⟨_,rfl⟩
  | _ =>
    obtain ⟨n,_,h⟩ := eventually a b
    exact ⟨n,single_hit h⟩

theorem resolve_failure :
    (∃ t, Closed t ∧ Hereditary t ∧ ¬ Has [] t A) ↔ ∃ n u, resolve n A = .no u := by
  constructor
  · intro e
    obtain ⟨_,_,h⟩ := failure_iff.mp e
    obtain ⟨⟨_,f,b⟩,g,_⟩ := search_some h
    exact catch_normal g f.hereditary b
  · rintro ⟨_,u,h⟩
    obtain ⟨c,f,g⟩ := resolve_no h
    exact ⟨u,c,f.hereditary,g⟩

theorem available_of_supported (a : supported A = true) : available A = true := by
  induction A with
  | meet X Y ih jh =>
    obtain ⟨s,q⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨ih s,jh q⟩
  | _ => exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl a)))

theorem available_of_positive (a : Demand A) : available A = true := by
  induction A with
  | meet X Y ih jh =>
    obtain ⟨s,q⟩ := demand_meet.mp a
    exact Bool.and_eq_true_iff.mpr ⟨ih s,jh q⟩
  | _ => exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr a)))

def decidePositive (A : Ty) (s : Demand A) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decideAvailable A (available_of_positive s)

end HP.Uniform
