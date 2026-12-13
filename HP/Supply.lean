import HP.Hints

/-! Symbolic synthesis. An output type contains only names already in the
    context, even when its argument check introduces further symbols. -/
namespace HP.Constraint
open Decision Fixed Tm

structure Search where
  out : Pick Ty
  test : Ty → Check

def Outputs (n : Nat) (f : Pick Ty) (P : Env → Ty → Prop) :=
  ∀ (k : Ty → Job) (q : Ty → Env → Prop), (∀ x, Stable n (q x)) →
    (∀ x, Fits n x → Spec n (k x) (fun ρ => q (val ρ x) ρ)) →
    Spec n (f k) (fun ρ => ∃ x, P ρ x ∧ q x ρ)

def ExactOut (n : Nat) (s : Search) (v : Env → Meaning) :=
  Outputs n s.out (fun ρ => (v ρ).out) ∧
  ∀ A, Fits n A → Checks n (s.test A) (fun ρ => (v ρ).test (val ρ A))

def checkParts (out : Pick Ty) (A : Ty) : Check :=
  every (fun X k => out (fun Y => unify X Y k)) (parts A)

def provide (out : Pick Ty) : Search := ⟨out,checkParts out⟩

theorem provide_ok (o : Outputs n out P) (u : ∀ X, Stable n (fun ρ => P ρ X)) :
    ExactOut n (provide out) (fun ρ => offers (P ρ)) := by
  refine ⟨o,?_⟩
  intro A a
  have stable (X) (e : X ∈ parts A) : Stable n (fun ρ => P ρ (val ρ X)) := by
    intro ρ σ h
    dsimp; rw [agree_val h (a.part e)]
    exact u _ _ _ h
  have item (X) (e : X ∈ parts A) :
      Checks n (fun k => out fun Y => unify X Y k) (fun ρ => P ρ (val ρ X)) := by
    intro k Q g t
    have b := a.part e
    apply (o _ (fun Y ρ => val ρ X = Y ∧ Q ρ) ?_ ?_).change
    · intro ρ
      constructor
      · rintro ⟨Y,p,rfl,z⟩; exact ⟨p,z⟩
      · exact fun ⟨p,z⟩ => ⟨_,p,rfl,z⟩
    · intro Y ρ σ h; dsimp; rw [agree_val h b,g ρ σ h]
    · intro Y m; exact unify_ok b m k Q g t
  apply (every_check stable item).change
  intro ρ
  simp [offers,val_parts]

def fromSlot (Γ : List Ty) (i : Nat) : Pick Ty := anyOf (lookupParts Γ i)

theorem in_image {xs : List Ty} {r : Ty → Prop} :
    (∃ x ∈ xs, r (val ρ x)) ↔ ∃ y ∈ xs.map (val ρ), r y := by
  constructor
  · rintro ⟨x,m,h⟩; exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,h⟩
  · rintro ⟨y,m,h⟩; obtain ⟨x,e,rfl⟩ := List.mem_map.mp m; exact ⟨x,e,h⟩

theorem slot_ok (h : FitsAll n Γ) (i : Nat) :
    Outputs n (fromSlot Γ i) (fun ρ A => A ∈ lookupParts (Γ.map (val ρ)) i) := by
  intro k q _ g
  have bound (X) (e : X ∈ lookupParts Γ i) : Fits n X := by
    obtain ⟨Y,u,a⟩ := List.mem_flatMap.mp e
    exact (h _ (List.mem_of_getElem? (show Γ[i]? = some Y by simpa using u))).part a
  apply (any_spec (fun X e => g X (bound X e))).change
  intro ρ
  have v : lookupParts (Γ.map (val ρ)) i = (lookupParts Γ i).map (val ρ) := by
    unfold lookupParts
    rw [List.getElem?_map]
    cases Γ[i]? <;> simp [val_parts]
  dsimp only; rw [v]
  exact in_image (r := fun Y => q Y ρ)

def step (arg : Ty → Check) (k : Ty → Job) : Ty → Job
  | .arr X Y => arg X (anyOf (parts Y) k)
  | _ => reject

def applyArg (out : Pick Ty) (arg : Ty → Check) : Pick Ty :=
  fun k => out (step arg k)

def Use (P : Env → Ty → Prop) (q : Ty → Env → Prop) : Ty → Env → Prop
  | .arr X Y, ρ => P ρ X ∧ ∃ C ∈ parts Y, q C ρ
  | _, _ => False

theorem apply_ok {P : Env → Ty → Prop} (o : Outputs n out F) (u : ∀ X, Stable n (fun ρ => P ρ X))
    (b : ∀ X, Fits n X → Checks n (arg X) (fun ρ => P ρ (val ρ X))) :
    Outputs n (applyArg out arg)
      (fun ρ C => ∃ X Y, F ρ (.arr X Y) ∧ P ρ X ∧ C ∈ parts Y) := by
  intro k q g h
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
      exact b X a.split.1 _ _ v rest
    | _ => exact impossible fun _ h => h
  apply (o _ _ old go).change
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

end HP.Constraint
