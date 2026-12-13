import HP.Logic

/-! Symbolic types reuse the syntax of types. The valuation changes only
    tag names. Shape mismatches fail before we evaluate the continuation. -/
namespace HP.Constraint
open Ty Decision Fixed

def val (ρ : Env) : Ty → Ty
  | .q k => .q (ρ k)
  | .top => .top
  | .p d => .p d
  | .arr X Y => .arr (val ρ X) (val ρ Y)
  | .meet X Y => .meet (val ρ X) (val ρ Y)

def pair (ρ : Env) (x : Link) := (val ρ x.1, val ρ x.2)
def Fits (n : Nat) (X : Ty) := ∀ i ∈ X.tags, i < n
def Ready (n : Nat) (x : Link) := Fits n x.1 ∧ Fits n x.2
def FitsAll (n : Nat) (Γ : List Ty) := ∀ A ∈ Γ, Fits n A

theorem fitsBound (X : Ty) : Fits (bound X) X := by
  induction X with
  | top | p => simp [Fits,Ty.tags]
  | q => simp [Fits,Ty.tags,bound]
  | arr X Y ih jh | meet X Y ih jh =>
    intro i h
    rw [bound]
    rcases List.mem_append.mp h with h|h
    · exact Nat.lt_of_lt_of_le (ih _ h) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (jh _ h) (Nat.le_max_right ..)

theorem Fits.up (h : Fits n X) (l : n ≤ m) : Fits m X :=
  fun _ e => Nat.lt_of_lt_of_le (h _ e) l

theorem Ready.up (h : Ready n x) (l : n ≤ m) : Ready m x := ⟨h.1.up l,h.2.up l⟩

theorem FitsAll.up (h : FitsAll n Γ) (l : n ≤ m) : FitsAll m Γ :=
  fun _ e => (h _ e).up l

theorem fits_chain (a : k < n) (b : FitsAll n xs) : Fits n (arrows xs (.q k)) := by
  intro i h
  rcases tags_arrows.mp h with rfl|⟨X,e,m⟩
  · exact a
  · exact b X e i m

theorem Fits.split (h : Fits n (.arr X Y)) : Fits n X ∧ Fits n Y :=
  ⟨fun _ e => h _ (List.mem_append_left _ e),fun _ e => h _ (List.mem_append_right _ e)⟩

theorem Fits.part (h : Fits n A) (e : X ∈ parts A) : Fits n X := by
  induction A with
  | top => cases e
  | meet A B ih jh =>
    rcases List.mem_append.mp e with e|e
    · exact ih (fun _ m => h _ (List.mem_append_left _ m)) e
    · exact jh (fun _ m => h _ (List.mem_append_right _ m)) e
  | _ => cases List.mem_singleton.mp e; exact h

theorem val_id (A : Ty) : val id A = A := by induction A <;> simp_all [val]

theorem val_tags (ρ : Env) (A : Ty) : (val ρ A).tags = A.tags.map ρ := by
  induction A <;> simp_all [val,Ty.tags]

theorem pair_tags (ρ : Env) (x : Link) : tagsOf (pair ρ x) = (tagsOf x).map ρ := by
  simp [tagsOf,pair,val_tags]

theorem val_parts (ρ : Env) (A : Ty) : parts (val ρ A) = (parts A).map (val ρ) := by
  induction A <;> simp_all [val,parts]

theorem val_chain (ρ : Env) (xs : List Ty) (k : Nat) :
    val ρ (arrows xs (.q k)) = arrows (xs.map (val ρ)) (.q (ρ k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [arrows_cons,val,ih,List.map_cons,arrows_cons]

theorem agree_val (e : Agree n ρ σ) (h : Fits n X) : val ρ X = val σ X := by
  induction X with
  | q i => exact congrArg Ty.q (e _ (h i List.mem_cons_self))
  | arr X Y ih jh | meet X Y ih jh =>
    rw [val,val,ih (fun _ m => h _ (List.mem_append_left _ m)),
      jh (fun _ m => h _ (List.mem_append_right _ m))]
  | _ => rfl

theorem agree_ctx (e : Agree n ρ σ) (h : FitsAll n Γ) :
    Γ.map (val ρ) = Γ.map (val σ) :=
  List.map_congr_left fun _ m => agree_val e (h _ m)

theorem agree_pair (e : Agree n ρ σ) (h : Ready n x) : pair ρ x = pair σ x :=
  Prod.ext (agree_val e h.1) (agree_val e h.2)

theorem agree_list {xs : List Link} (e : Agree n ρ σ) (h : ∀ x ∈ xs, Ready n x) :
    xs.map (pair ρ) = xs.map (pair σ) :=
  List.map_congr_left fun _ m => agree_pair e (h _ m)

def unify : Ty → Ty → Check
  | .top, .top => id
  | .q i, .q j => requireEq i j
  | .p i, .p j => if i = j then id else fun _ => reject
  | .arr A B, .arr C D | .meet A B, .meet C D => fun k => unify A C (unify B D k)
  | _, _ => fun _ => reject

theorem unify_ok (h : Fits n X) (g : Fits n Y) :
    Checks n (unify X Y) (fun ρ => val ρ X = val ρ Y) := by
  induction X generalizing Y with
  | q i =>
    cases Y with
    | q j => exact (eq_ok (h i List.mem_cons_self) (g j List.mem_cons_self)).change fun _ => by simp [val]
    | _ => exact no.change fun _ => by simp [val]
  | p i =>
    cases Y with
    | p j =>
      rw [unify]; split
      · rename_i e; exact yes.change fun _ => by simp [e]
      · rename_i e; exact no.change fun _ => by simp [val,e]
    | _ => exact no.change fun _ => by simp [val]
  | top =>
    cases Y with
    | top => exact yes.change fun _ => by simp
    | _ => exact no.change fun _ => by simp [val]
  | arr A B ih jh =>
    cases Y with
    | arr C D =>
      apply ((ih h.split.1 g.split.1).both (jh h.split.2 g.split.2) ?_).change
      · intro ρ; simp [val]
      intro ρ σ e; dsimp; rw [agree_val e h.split.2,agree_val e g.split.2]
    | _ => exact no.change fun _ => by simp [val]
  | meet A B ih jh =>
    cases Y with
    | meet C D =>
      have a := Fits.split (X := A) (Y := B) h
      have c := Fits.split (X := C) (Y := D) g
      apply ((ih a.1 c.1).both (jh a.2 c.2) ?_).change
      · intro ρ; simp [val]
      intro ρ σ e; dsimp; rw [agree_val e a.2,agree_val e c.2]
    | _ => exact no.change fun _ => by simp [val]

theorem Ready.tags (h : Ready n x) (e : i ∈ tagsOf x) : i < n :=
  (List.mem_append.mp e).elim (h.1 i) (h.2 i)

def avoid (i : Nat) (x : Link) := every (requireNe i) (tagsOf x)
def disjoint (x y : Link) := every (fun i => avoid i y) (tagsOf x)

theorem avoid_ok (a : i < n) (h : Ready n x) :
    Checks n (avoid i x) (fun ρ => ρ i ∉ tagsOf (pair ρ x)) := by
  have g : ∀ j ∈ tagsOf x, Stable n (fun ρ => ρ i ≠ ρ j) := by
    intro j v ρ σ e; dsimp; rw [e _ a,e _ (h.tags v)]
  apply (every_check g (fun _ v => ne_ok a (h.tags v))).change
  intro ρ; simp [pair_tags,ne_comm]

theorem disjoint_ok (a : Ready n x) (b : Ready n y) :
    Checks n (disjoint x y) (fun ρ => Cross (pair ρ x) (pair ρ y)) := by
  have g : ∀ i ∈ tagsOf x, Stable n (fun ρ => ρ i ∉ tagsOf (pair ρ y)) := by
    intro i v ρ σ e; dsimp; rw [e _ (a.tags v),agree_pair e b]
  apply (every_check g (fun _ v => avoid_ok (a.tags v) b)).change
  intro ρ; simp [Cross,pair_tags]

def apart (i : Nat) : List Link → Check
  | [], k => k
  | x::xs, k => avoid i x (every (disjoint x) xs (apart i xs k))

theorem apart_ok (a : i < n) (b : ∀ x ∈ xs, Ready n x) :
    Checks n (apart i xs) (fun ρ => Separate (ρ i) (xs.map (pair ρ))) := by
  induction xs with
  | nil => exact yes.change fun _ => by simp [Separate]
  | cons x xs ih =>
    have u := b x List.mem_cons_self
    have v : ∀ y ∈ xs, Ready n y := fun y h => b y (List.mem_cons_of_mem _ h)
    have z := ih v
    have gp : ∀ y ∈ xs, Stable n (fun ρ => Cross (pair ρ x) (pair ρ y)) := by
      intro y m ρ σ e; dsimp; rw [agree_pair e u,agree_pair e (v y m)]
    have t : Stable n (fun ρ => Separate (ρ i) (xs.map (pair ρ))) := by
      intro ρ σ e; dsimp; rw [e _ a,agree_list e v]
    have f : Stable n (fun ρ => (∀ y ∈ xs, Cross (pair ρ x) (pair ρ y)) ∧
        Separate (ρ i) (xs.map (pair ρ))) := by
      intro ρ σ e
      exact and_congr (forall_congr' fun y => forall_congr' fun m => gp y m ρ σ e) (t ρ σ e)
    apply ((avoid_ok a u).both
      ((every_check gp (fun y m => disjoint_ok u (v y m))).both z t) f).change
    intro ρ
    simp only [Separate,List.map_cons,List.pairwise_cons,List.forall_mem_cons,
      List.forall_mem_map,Cross]
    constructor
    · rintro ⟨w,p,q,r⟩; exact ⟨⟨w,q⟩,p,r⟩
    · rintro ⟨⟨w,q⟩,p,r⟩; exact ⟨w,p,q,r⟩

end HP.Constraint
