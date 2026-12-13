import HP.TagStore
import HP.FixedDecision

/-! A job continues the search with a fresh-name counter and a constraint
    store. A test may backtrack into a previous choice. -/
namespace HP.Constraint

abbrev Job := Nat → Store → Bool
abbrev Check := Job → Job
abbrev Pick (α : Type) := (α → Job) → Job

def Agree (n : Nat) (ρ σ : Env) := ∀ i, i < n → ρ i = σ i
def Stable (n : Nat) (P : Env → Prop) :=
  ∀ ρ σ, Agree n ρ σ → (P ρ ↔ P σ)

theorem Agree.down (a : Agree m ρ σ) (l : n ≤ m) : Agree n ρ σ :=
  fun i h => a i (Nat.lt_of_lt_of_le h l)

theorem Stable.up (h : Stable n P) (l : n ≤ m) : Stable m P :=
  fun _ _ a => h _ _ (a.down l)

theorem Stable.and (h : Stable n P) (e : Stable n Q) :
    Stable n (fun ρ => P ρ ∧ Q ρ) :=
  fun _ _ a => and_congr (h _ _ a) (e _ _ a)

theorem Stable.change (h : Stable n P) (e : ∀ ρ, P ρ ↔ Q ρ) : Stable n Q :=
  fun ρ σ a => (e ρ).symm.trans ((h _ _ a).trans (e σ))

/-- The remaining continuation can impose further constraints on old names. -/
def Spec (n : Nat) (f : Job) (P : Env → Prop) :=
  ∀ m, n ≤ m → ∀ s : Store, Stable m s.Ok →
    (f m s = true ↔ ∃ ρ, s.Ok ρ ∧ P ρ)

theorem Spec.up (h : Spec n f P) (l : n ≤ m) : Spec m f P :=
  fun _ b => h _ (Nat.le_trans l b)

theorem Spec.change (h : Spec n f P) (e : ∀ ρ, P ρ ↔ Q ρ) : Spec n f Q := by
  intro m l s g
  rw [h m l s g]
  exact exists_congr fun ρ => and_congr_right fun _ => e ρ

def Checks (n : Nat) (f : Check) (P : Env → Prop) :=
  ∀ (k : Job) (Q : Env → Prop), Stable n Q → Spec n k Q →
    Spec n (f k) (fun ρ => P ρ ∧ Q ρ)

theorem Checks.change (h : Checks n f P) (e : ∀ ρ, P ρ ↔ Q ρ) : Checks n f Q :=
  fun k R g r => (h k R g r).change fun ρ => and_congr (e ρ) Iff.rfl

theorem Checks.both (h : Checks n f P) (g : Checks n u Q) (q : Stable n Q) :
    Checks n (fun k => f (u k)) (fun ρ => P ρ ∧ Q ρ) :=
  fun k _ a b => (h (u k) _ (q.and a) (g k _ a b)).change fun _ => and_assoc.symm

theorem yes : Checks n id (fun _ => True) :=
  fun _ _ _ h => h.change (fun _ => by simp)

def reject : Job := fun _ _ => false

theorem impossible {P : Env → Prop} (e : ∀ ρ, ¬P ρ) : Spec n reject P := by
  intro m l s g
  exact iff_of_false (by decide : false ≠ true) (fun ⟨ρ,_,p⟩ => e ρ p)

theorem no : Checks n (fun _ => reject) (fun _ => False) := by
  intro k Q g h
  exact impossible fun _ e => e.1

def anyOf {α : Type} (xs : List α) (f : α → Job) : Job :=
  fun m s => xs.any (fun a => f a m s)

theorem any_spec {xs : List α} {f : α → Job} {P : α → Env → Prop}
    (h : ∀ x ∈ xs, Spec n (f x) (P x)) :
    Spec n (anyOf xs f) (fun ρ => ∃ x ∈ xs, P x ρ) := by
  intro m l s a
  rw [anyOf,List.any_eq_true]
  constructor
  · rintro ⟨x,b,e⟩
    obtain ⟨ρ,g,d⟩ := (h x b m l s a).mp e
    exact ⟨ρ,g,x,b,d⟩
  · rintro ⟨ρ,g,x,b,d⟩
    exact ⟨x,b,(h x b m l s a).mpr ⟨ρ,g,d⟩⟩

def every {α : Type} (f : α → Check) : List α → Check
  | [], k => k
  | x::xs, k => f x (every f xs k)

theorem every_check {xs : List α} {f : α → Check} {P : α → Env → Prop}
    (g : ∀ x ∈ xs, Stable n (P x)) (h : ∀ x ∈ xs, Checks n (f x) (P x)) :
    Checks n (every f xs) (fun ρ => ∀ x ∈ xs, P x ρ) := by
  induction xs with
  | nil => exact yes.change fun _ => by simp
  | cons x xs ih =>
    have r := ih (fun y a => g y (List.mem_cons_of_mem _ a))
      (fun y a => h y (List.mem_cons_of_mem _ a))
    have s : Stable n (fun ρ => ∀ y ∈ xs, P y ρ) := by
      intro ρ σ a
      exact forall_congr' fun y => forall_congr' fun b => g y (List.mem_cons_of_mem _ b) _ _ a
    exact ((h x List.mem_cons_self).both r s).change fun _ => by simp

def requireEq (a b : Nat) : Check :=
  fun k n s => k n { s with eqs := (a,b)::s.eqs }

def requireNe (a b : Nat) : Check :=
  fun k n s => k n { s with neqs := (a,b)::s.neqs }

theorem add_ok (add : Store → Store) (p : Stable n P)
    (d : ∀ s ρ, (add s).Ok ρ ↔ s.Ok ρ ∧ P ρ) :
    Checks n (fun k m s => k m (add s)) P := by
  intro k q _ h m l s u
  rw [h m l (add s) ((u.and (p.up l)).change (fun ρ => (d s ρ).symm))]
  exact exists_congr fun _ => (and_congr (d _ _) Iff.rfl).trans and_assoc

theorem eq_ok (i : a < n) (j : b < n) :
    Checks n (requireEq a b) (fun ρ => ρ a = ρ b) := by
  apply add_ok (fun s => {s with eqs := (a,b)::s.eqs})
  · intro ρ σ e; dsimp; rw [e a i,e b j]
  intro s ρ
  simp [Store.Ok,EqOK,and_comm,and_left_comm]

theorem ne_ok (i : a < n) (j : b < n) :
    Checks n (requireNe a b) (fun ρ => ρ a ≠ ρ b) := by
  apply add_ok (fun s => {s with neqs := (a,b)::s.neqs})
  · intro ρ σ e; dsimp; rw [e a i,e b j]
  intro s ρ
  simp [Store.Ok,NeOK,and_comm,and_left_comm]

def fresh : Pick Nat := fun k m s => k m (m+1) s

theorem fresh_spec {k : Nat → Job} {p : Nat → Env → Prop}
    (old : ∀ x, Stable n (p x))
    (h : ∀ m, n ≤ m → Spec (m+1) (k m) (fun ρ => p (ρ m) ρ)) :
    Spec n (fresh k) (fun ρ => ∃ x, p x ρ) := by
  intro m l s g
  rw [fresh,h m l (m+1) (Nat.le_refl _) s (g.up (Nat.le_succ _))]
  constructor
  · rintro ⟨ρ,a,v⟩; exact ⟨ρ,a,_,v⟩
  · rintro ⟨ρ,a,x,v⟩
    let σ : Env := fun i => if i = m then x else ρ i
    have e : Agree m ρ σ := fun _ b => (if_neg (Nat.ne_of_lt b)).symm
    refine ⟨σ,(g ρ σ e).mp a,?_⟩
    change p (σ m) σ
    rw [show σ m = x from if_pos rfl]
    exact (old x ρ σ (e.down l)).mp v

def finish (b : Nat) : Job := fun _ s => s.possible b

theorem finish_spec : Spec b (finish b) (Fixes b) := by
  intro m l s g
  rw [finish,Store.possible_iff]
  exact exists_congr fun _ => and_comm

def sat (b : Nat) (f : Check) := f (finish b) b {}

theorem sat_iff (t : Checks b f P) :
    sat b f = true ↔ ∃ ρ, P ρ ∧ Fixes b ρ := by
  have a : Stable b (Fixes b) := by
    intro ρ σ h
    exact forall_congr' fun i => forall_congr' fun l => by rw [h i l]
  have g : ({} : Store).Ok = (fun _ => True) := by
    funext ρ; exact propext (by simp [Store.Ok,EqOK,NeOK])
  rw [sat,t _ _ a finish_spec b (Nat.le_refl _) {} (by rw [g]; exact fun _ _ _ => Iff.rfl),g]
  simp

end HP.Constraint
