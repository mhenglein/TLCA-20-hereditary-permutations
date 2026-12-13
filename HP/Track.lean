import HP.Gate

/-! Bidirectional checking relative to finite lists of marker witnesses.
    A failed search has meaning only when the lists are large enough. -/
namespace HP.Fixed
open Ty Tm Decision

/-- The application discipline for a beta-normal term. -/
def Headed : Tm → Prop
  | .lam _ => False
  | _ => True

def Normal : Tm → Prop
  | .var _ => True
  | .lam u => Normal u
  | .app f u => Headed f ∧ Normal f ∧ Normal u

abbrev Menu := Nat → List Link

def introTest (L : Menu) (body : Ty → Ty → Bool) : Ty → Bool
  | .top => true
  | .q _ => false
  | .meet A B => introTest L body A && introTest L body B
  | .arr A B => body A B
  | .p d => (L (d+1)).any (fun x => body x.1 x.2)

def gate (L : Menu) (Γ : List Ty) (t : Tm) : Menu :=
  fun d => if possible Γ 1 t then L d else []

theorem gate_subset (m : x ∈ gate L Γ t d) : x ∈ L d := by
  unfold gate at m
  split at m
  · exact m
  · cases m

def run (L : Menu) : Tm → List Ty → View
  | .var i, Γ => offer (lookupParts Γ i)
  | .app f a, Γ => offer (consume (run L f Γ).out (run L a Γ).test)
  | .lam t, Γ => ⟨[],introTest (gate L Γ t) (fun X => (run L t (X::Γ)).test)⟩

def Valid (L : Menu) := ∀ d X Y, (X,Y) ∈ L d → Rel d X Y

theorem sound_offer (h : ∀ X ∈ xs, Has Γ t X) :
    ∀ A, supply xs A = true → Has Γ t A := by
  intro A s
  rw [supply,List.all_eq_true] at s
  exact from_parts fun _ e => h _ (List.contains_iff_mem.mp (s _ e))

theorem run_sound (v : Valid L) (t : Tm) (Γ : List Ty) :
    (∀ X ∈ (run L t Γ).out, Has Γ t X) ∧
    (∀ A, (run L t Γ).test A = true → Has Γ t A) := by
  induction t generalizing Γ with
  | var i =>
    have a : ∀ X ∈ lookupParts Γ i, Has Γ (var i) X := by
      intro X h
      obtain ⟨Y,m,z⟩ := List.mem_flatMap.mp h
      exact part_typed (.var (by simpa using m)) z
    exact ⟨a,sound_offer a⟩
  | app f u ih jh =>
    have a : ∀ X ∈ consume (run L f Γ).out (run L u Γ).test, Has Γ (app f u) X := by
      intro X h
      obtain ⟨A,B,m,e,k⟩ := consume_mem.mp h
      exact part_typed (.app ((ih Γ).1 _ m) ((jh Γ).2 A e)) k
    exact ⟨a,sound_offer a⟩
  | lam t ih =>
    refine ⟨by simp [run],?_⟩
    intro A
    change introTest (gate L Γ t) (fun X => (run L t (X::Γ)).test) A = true → _
    induction A with
    | top => exact fun _ => .top
    | q => intro e; cases e
    | arr A B => exact fun e => .lam ((ih _).2 _ e)
    | meet A B u w =>
      intro e
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp e
      exact .intro (u x) (w y)
    | p d =>
      intro e
      rw [introTest,List.any_eq_true] at e
      obtain ⟨⟨X,Y⟩,m,h⟩ := e
      exact .perm (v _ _ _ (gate_subset m)) ((ih _).2 _ h)

/-- Bound the number of intersection branches at every subtype.
    Marker links never increase this quantity. -/
def breadth : Ty → Nat
  | .arr X Y => max (breadth X) (breadth Y)
  | .meet X Y => breadth X + breadth Y
  | _ => 1

theorem breadth_pos (A : Ty) : 0 < breadth A := by
  induction A <;> simp only [breadth] <;> omega

theorem breadth_parts (m : B ∈ parts A) : breadth B ≤ breadth A := by
  induction A with
  | meet X Y ih jh =>
    rw [breadth]
    rcases List.mem_append.mp m with e|e
    · exact Nat.le_trans (ih e) (Nat.le_add_right ..)
    · exact Nat.le_trans (jh e) (Nat.le_add_left ..)
  | top => cases m
  | _ => cases List.mem_singleton.mp m; exact Nat.le_refl _

theorem breadth_chain (f : ∀ A ∈ xs, breadth A = 1) :
    breadth (arrows xs (.q k)) = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [arrows_cons,breadth,f x List.mem_cons_self,
      ih (fun _ e => f _ (List.mem_cons_of_mem _ e))]
    rfl

theorem breadth_link (r : Rel d X Y) : breadth X = 1 ∧ breadth Y = 1 := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | next _ _ p ih =>
    constructor
    · apply breadth_chain
      intro A h
      obtain ⟨x,e,rfl⟩ := List.mem_map.mp h
      exact (ih x (p.mem_iff.mp e)).2
    · apply breadth_chain
      intro A h
      obtain ⟨x,e,rfl⟩ := List.mem_map.mp h
      exact (ih x e).1

def price (m : Nat) : Tm → Nat
  | .var _ => 0
  | .lam t => m * (price m t + 1)
  | .app f u => m * (price m f + price m u + 1)

theorem thin_parts (h : B ∈ parts A) :
    parts (thin b C B) ⊆ parts (thin b C A) := by
  induction A with
  | top => cases h
  | meet X Y ih jh =>
    rw [thin,parts]
    rcases List.mem_append.mp h with e|e
    · exact fun _ a => List.mem_append_left _ (ih e a)
    · exact fun _ a => List.mem_append_right _ (jh e a)
  | _ => cases List.mem_singleton.mp h; exact List.Subset.refl _

/-- Every sufficiently inclusive list with at most w entries works.
    This quantifier lets several subproofs share the same transformation. -/
def Plan (w n : Nat) (P : List Nat → Prop) :=
  ∃ D : List Nat, D.length ≤ n ∧ ∀ C : List Nat, D ⊆ C → C.length ≤ w → P C

theorem free (h : ∀ C : List Nat, C.length ≤ w → P C) : Plan w n P :=
  ⟨[],Nat.zero_le _,fun C _ => h C⟩

theorem Plan.weaken (u : Plan w n P) (le : n ≤ r) : Plan w r P := by
  obtain ⟨D,a,e⟩ := u
  exact ⟨D,Nat.le_trans a le,e⟩

theorem Plan.change (u : Plan w n P) (f : ∀ C, P C → Q C) : Plan w n Q := by
  obtain ⟨D,a,e⟩ := u
  exact ⟨D,a,fun C g s => f C (e C g s)⟩

theorem Plan.mark (u : Plan w n P) (k : Nat)
    (f : ∀ C : List Nat, k ∈ C → C.length ≤ w → P C → Q C) :
    Plan w (n+1) Q := by
  obtain ⟨D,a,e⟩ := u
  refine ⟨k::D,Nat.succ_le_succ a,?_⟩
  intro C v s
  obtain ⟨g,m⟩ := List.cons_subset.mp v
  exact f C g s (e C m s)

theorem Plan.both (u : Plan w n P) (v : Plan w m Q)
    (f : ∀ C, P C → Q C → R C) : Plan w (n+m) R := by
  obtain ⟨D,a,e⟩ := u
  obtain ⟨E,b,g⟩ := v
  refine ⟨D++E,by rw [List.length_append]; omega,?_⟩
  intro C h r
  exact f C (e C (fun _ m => h (List.mem_append_left _ m)) r)
    (g C (fun _ m => h (List.mem_append_right _ m)) r)

end HP.Fixed
