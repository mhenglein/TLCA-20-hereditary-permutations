import HP.Supply

/-! The symbolic checker is exact at each structural budget. The earlier
    small derivation theorem supplies a complete budget on normal forms. -/
namespace HP.Constraint
open Fixed Decision Tm

def introCheck (w : Nat) (Γ : List Ty) (t : Tm) (body : Ty → Ty → Check) : Ty → Check
  | .top => id
  | .q _ => fun _ => reject
  | .arr X Y => body X Y
  | .meet X Y => fun k => introCheck w Γ t body X (introCheck w Γ t body Y k)
  | .p d => fun k => witness w d Γ t fun x => body x.1 x.2 k

def search (w : Nat) : Tm → List Ty → Search
  | .var i, Γ => provide (fromSlot Γ i)
  | .app f a, Γ => provide (applyArg (search w f Γ).out (search w a Γ).test)
  | .lam t, Γ => ⟨fun _ => reject,introCheck w Γ t (fun X => (search w t (X::Γ)).test)⟩

def CorrectAt (w : Nat) (t : Tm) :=
  ∀ n Γ, FitsAll n Γ →
    ExactOut n (search w t Γ) (fun ρ => meaning w t (Γ.map (val ρ)))

theorem binder (ih : CorrectAt w t) (h : FitsAll n Γ) (u : Ready n x) :
    Checks n ((search w t (x.1::Γ)).test x.2)
      (fun ρ => (meaning w t (val ρ x.1 :: Γ.map (val ρ))).test (val ρ x.2)) :=
  (ih n _ (List.forall_mem_cons.mpr ⟨u.1,h⟩)).2 _ u.2

theorem marker (ih : CorrectAt w t) (h : FitsAll n Γ) :
    Checks n (fun k => witness w d Γ t fun x => (search w t (x.1::Γ)).test x.2 k)
      (fun ρ => ∃ X Y, Shape w (d+1) X Y ∧
        (meaning w t (X::Γ.map (val ρ))).test Y) := by
  intro k Q a b
  let q := fun x : Link => fun ρ : Env =>
    (meaning w t (x.1::Γ.map (val ρ))).test x.2 ∧ Q ρ
  have g : ∀ x, Stable n (q x) := by
    intro x ρ σ e
    unfold q
    rw [agree_ctx e h,a _ _ e]
  have f := select_spec (generate_spec w d) (plans w Γ t)
  apply (f n _ q g (fun m l x u => binder ih (h.up l) u k Q (a.up l) (b.up l))).change
  intro ρ
  constructor
  · rintro ⟨x,⟨s,_⟩,r,e⟩
    exact ⟨⟨_,_,s,r⟩,e⟩
  · rintro ⟨⟨X,Y,s,r⟩,e⟩
    exact ⟨(X,Y),⟨s,admits_typed s (meaning_sound r)⟩,r,e⟩

theorem intro_ok (ih : CorrectAt w t) (g : FitsAll n Γ) (a : Fits n A) :
    Checks n (introCheck w Γ t (fun X => (search w t (X::Γ)).test) A)
      (fun ρ => (meaning w (lam t) (Γ.map (val ρ))).test (val ρ A)) := by
  induction A with
  | top => exact yes
  | q => exact no
  | arr X Y => exact binder (x := (X,Y)) ih g a.split
  | p d => exact marker ih g
  | meet X Y u v =>
    have s := Fits.split (X := X) (Y := Y) a
    apply (u s.1).both (v s.2)
    intro ρ σ e; dsimp only; rw [agree_ctx e g,agree_val e s.2]

theorem search_ok (t : Tm) (w : Nat) : CorrectAt w t := by
  induction t with
  | var i =>
    intro n Γ g
    apply provide_ok (slot_ok g i)
    intro X ρ σ e; dsimp only; rw [agree_ctx e g]
  | app f t ih jh =>
    intro n Γ g
    have u (X : Ty) : Stable n
        (fun ρ => (meaning w t (Γ.map (val ρ))).test X) := by
      intro ρ σ e; dsimp only; rw [agree_ctx e g]
    apply provide_ok (apply_ok (ih n Γ g).1 u (jh n Γ g).2)
    intro X ρ σ e; dsimp only; rw [agree_ctx e g]
  | lam t ih =>
    intro n Γ g
    refine ⟨?_,fun _ a => intro_ok ih g a⟩
    intro k q h e
    exact impossible fun _ ⟨_,u,_⟩ => u

def trial (w : Nat) (t : Tm) (A : Ty) : Bool :=
  sat (bound A) ((search w t []).test A)

theorem trial_iff :
    trial w t A = true ↔ (meaning w t []).test A := by
  have g := (search_ok t w (bound A) [] (by simp [FitsAll])).2 A (fitsBound A)
  rw [trial,sat_iff g]
  constructor
  · rintro ⟨ρ,c,f⟩
    have l : val ρ A = A := (agree_val (σ := id) f (fitsBound A)).trans (val_id A)
    simpa only [l,List.map_nil] using c
  · intro c; exact ⟨id,by simpa only [val_id,List.map_nil] using c,fun _ _ => rfl⟩

/-- A narrow attempt may certify success. Every failure reaches the
    complete structural bound. Neither attempt enumerates tag values. -/
def test (t : Tm) (A : Ty) : Bool :=
  trial 1 t A || trial (width t A) t A

theorem sound (h : test t A = true) : Has [] t A := by
  rcases Bool.or_eq_true_iff.mp h with e|e <;> exact meaning_sound (trial_iff.mp e)

theorem complete (n : Normal t) (h : Has [] t A) : test t A = true :=
  Bool.or_eq_true_iff.mpr (.inr (trial_iff.mpr (meaning_complete n h)))

theorem test_iff (n : Normal t) : test t A = true ↔ Has [] t A :=
  ⟨sound,complete n⟩

def decideFixed (t : Tm) (A : Ty) (n : Normal t) : Decidable (Has [] t A) :=
  decidable_of_iff (test t A = true) (test_iff n)

end HP.Constraint
