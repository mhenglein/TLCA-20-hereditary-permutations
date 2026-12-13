import HP.MatchPlan

/-! The final continuation fixes names below b. Carry this fact through
    the existing symbolic operations so a local match can safely use
    concrete tag comparisons. The predicates still quantify over all
    incoming stores and allow backtracking. -/
namespace HP.Matching
open Constraint Decision

def Under (b n : Nat) (f : Check) (P : Env → Prop) :=
  ∀ k Q, Stable n Q → Spec n k Q → (∀ ρ, Q ρ → Fixes b ρ) →
    Spec n (f k) (fun ρ => P ρ ∧ Q ρ)

theorem under_of (h : Checks n f P) : Under b n f P :=
  fun k Q a z _ => h k Q a z

theorem Under.change (h : Under b n f P) (e : ∀ ρ, Fixes b ρ → (P ρ ↔ Q ρ)) :
    Under b n f Q :=
  fun k R g s r => (h k R g s r).change fun ρ =>
    and_congr_left fun m => e ρ (r _ m)

theorem Under.both (h : Under b n f P) (g : Under b n u Q) (q : Stable n Q) :
    Under b n (fun k => f (u k)) (fun ρ => P ρ ∧ Q ρ) :=
  fun k _ a s r => (h (u k) _ (q.and a) (g k _ a s r)
    (fun ρ e => r ρ e.2)).change fun _ => and_assoc.symm

theorem under_all {xs : List α} {f : α → Check} {P : α → Env → Prop}
    (g : ∀ x ∈ xs, Stable n (P x)) (h : ∀ x ∈ xs, Under b n (f x) (P x)) :
    Under b n (every f xs) (fun ρ => ∀ x ∈ xs, P x ρ) := by
  induction xs with
  | nil => exact (under_of yes).change fun _ _ => by simp
  | cons x xs ih =>
    have r := ih (fun y a => g y (List.mem_cons_of_mem _ a))
      (fun y a => h y (List.mem_cons_of_mem _ a))
    have s : Stable n (fun ρ => ∀ y ∈ xs, P y ρ) := by
      intro ρ σ a
      exact forall_congr' fun y => forall_congr' fun m => g y (List.mem_cons_of_mem _ m) _ _ a
    exact ((h x List.mem_cons_self).both r s).change fun _ _ => by simp

/-- Test the current store before running the rest of the branch.
    A successful continuation itself supplies a model fixing b. -/
def viable (b : Nat) : Check := fun k m s => s.possible b && k m s

theorem viable_ok : Under b n (viable b) (fun _ => True) := by
  intro k Q _ h fix m l s g
  rw [viable,Bool.and_eq_true,Store.possible_iff,h m l s g]
  constructor
  · exact fun ⟨_,ρ,a,c⟩ => ⟨ρ,a,trivial,c⟩
  · exact fun ⟨ρ,a,_,c⟩ => ⟨⟨ρ,fix ρ c,a⟩,ρ,a,c⟩

theorem under_sat (h : Under b b f P) :
    sat b f = true ↔ ∃ ρ, P ρ ∧ Fixes b ρ := by
  have a : Stable b (Fixes b) := by
    intro ρ σ h
    exact forall_congr' fun i => forall_congr' fun l => by rw [h i l]
  have g : ({} : Store).Ok = (fun _ => True) := by
    funext ρ; exact propext (by simp [Store.Ok,EqOK,NeOK])
  rw [sat,h _ _ a finish_spec (fun _ q => q) b (Nat.le_refl _) {}
    (by rw [g]; exact fun _ _ _ => Iff.rfl),g]
  simp

def Gives (b n : Nat) (f : Pick Ty) (P : Env → Ty → Prop) :=
  ∀ (k : Ty → Job) (q : Ty → Env → Prop), (∀ x, Stable n (q x)) →
    (∀ x, Fits n x → Spec n (k x) (fun ρ => q (val ρ x) ρ)) →
    (∀ x ρ, q x ρ → Fixes b ρ) →
    Spec n (f k) (fun ρ => ∃ x, P ρ x ∧ q x ρ)

def Exact (b n : Nat) (s : Search) (v : Env → Meaning) :=
  Gives b n s.out (fun ρ => (v ρ).out) ∧
  ∀ A, Fits n A → Under b n (s.test A) (fun ρ => (v ρ).test (val ρ A))

theorem demand_ok (o : Gives b n out P) (u : ∀ X, Stable n (fun ρ => P ρ X)) :
    Exact b n (provide out) (fun ρ => offers (P ρ)) := by
  refine ⟨o,?_⟩
  intro A a
  have stable (X) (e : X ∈ parts A) : Stable n (fun ρ => P ρ (val ρ X)) := by
    intro ρ σ h
    dsimp; rw [agree_val h (a.part e)]
    exact u _ _ _ h
  have item (X) (e : X ∈ parts A) :
      Under b n (fun k => out fun Y => unify X Y k) (fun ρ => P ρ (val ρ X)) := by
    intro k Q g t fix
    have fits := a.part e
    apply (o _ (fun Y ρ => val ρ X = Y ∧ Q ρ) ?_ ?_ (fun _ ρ z => fix ρ z.2)).change
    · intro ρ
      constructor
      · rintro ⟨Y,p,rfl,z⟩; exact ⟨p,z⟩
      · exact fun ⟨p,z⟩ => ⟨_,p,rfl,z⟩
    · intro Y ρ σ h; dsimp; rw [agree_val h fits,g ρ σ h]
    · intro Y m; exact unify_ok fits m k Q g t
  apply (under_all stable item).change
  intro ρ _
  simp [offers,val_parts]

theorem argument_ok {P : Env → Ty → Prop} (o : Gives b n out F) (u : ∀ X, Stable n (fun ρ => P ρ X))
    (argOK : ∀ X, Fits n X → Under b n (arg X) (fun ρ => P ρ (val ρ X))) :
    Gives b n (applyArg out arg)
      (fun ρ C => ∃ X Y, F ρ (.arr X Y) ∧ P ρ X ∧ C ∈ parts Y) := by
  intro k q g h fix
  have st (Y : Ty) : Stable n (fun ρ => ∃ C ∈ parts Y, q C ρ) :=
    fun _ _ e => exists_congr fun _ => and_congr Iff.rfl (g _ _ _ e)
  have old (X) : Stable n (Use P q X) := by
    cases X with
    | arr X Y => exact (u X).and (st Y)
    | _ => exact fun _ _ _ => Iff.rfl
  have go (A) (a : Fits n A) : Spec n (step arg k A) (fun ρ => Use P q (val ρ A) ρ) := by
    cases A with
    | arr X Y =>
      have r := a.split.2
      have tail := any_spec (fun C (e : C ∈ parts Y) => h C (r.part e))
      have rest : Spec n (anyOf (parts Y) k) (fun ρ => ∃ C ∈ parts (val ρ Y), q C ρ) := by
        apply tail.change
        intro ρ
        rw [val_parts]
        exact in_image (r := fun Z => q Z ρ)
      have v : Stable n (fun ρ => ∃ C ∈ parts (val ρ Y), q C ρ) := by
        intro ρ σ e; dsimp; rw [agree_val e r]; exact st _ _ _ e
      exact argOK X a.split.1 _ _ v rest (fun ρ ⟨C,_,f⟩ => fix C ρ f)
    | _ => exact impossible fun _ h => h
  have keep (A : Ty) (ρ : Env) : Use P q A ρ → Fixes b ρ := by
    cases A with
    | arr => exact fun ⟨_,C,_,f⟩ => fix C ρ f
    | _ => exact fun f => False.elim f
  apply (o _ _ old go keep).change
  intro ρ
  constructor
  · rintro ⟨X,f,u⟩
    cases X with
    | arr A B =>
      obtain ⟨a,C,c,v⟩ := u
      exact ⟨C,⟨A,B,f,a,c⟩,v⟩
    | _ => cases u
  · rintro ⟨C,⟨A,B,f,a,c⟩,v⟩
    exact ⟨.arr A B,f,a,C,c,v⟩

end HP.Matching
