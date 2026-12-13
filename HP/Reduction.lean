import HP.Oracle

/-! Exact reduction of the full common-type problem. Each arrow on the
    result spine asks about one arity and then adds one child declaration.
    The same traversal checks whether the finite algorithm applies. -/
namespace HP.Joint
open Tm Decision Uniform Fixed Family
variable {gate : Request → Bool} {q : Oracle}

abbrev MatrixTest := Nat → List (List Request) → Bool

def inspect (f : MatrixTest) (X : Ty) (ds : List Ty) (C : Ty) :=
  (orders ds.length (List.range ds.length)).all fun js =>
    f ds.length (table (select ds js) (rows X ds.length C))

def descend (f : MatrixTest) (endpoint : Bool) (X : Ty) : List Ty → Ty → Bool
  | _, .top => true
  | _, .p _ | _, .q _ => endpoint
  | ds, .meet A B => descend f endpoint X ds A && descend f endpoint X ds B
  | ds, .arr A B => inspect f X ds (.arr A B) && descend f endpoint X (A::ds) B

def run (q : Oracle) : MatrixTest := fun n rs => boxes (ask q) rs n
def guardFor (gate : Request → Bool) : MatrixTest := fun _ => approved gate

theorem inspect_iff (o : Valid gate q) (g : inspect (guardFor gate) X ds (.arr A B) = true) :
    inspect (run q) X ds (.arr A B) = true ↔ AtHead X ds (.arr A B) := by
  simp only [neutral_iff,inspect,List.all_eq_true,orders_iff List.length_range] at g ⊢
  apply forall_congr'
  intro js
  apply forall_congr'
  intro p
  have e : (select ds js).length = ds.length := by
    rw [select,List.length_map,p.length_eq,List.length_range]
  have h := decide_table (ds := select ds js) (rs := rows X ds.length (.arr A B))
    o (by rw [e]; exact rows_length) (g js p)
  rw [e] at h
  exact h

theorem descend_iff (o : Valid gate q) (g : descend (guardFor gate) true X ds Y = true) :
    descend (run q) false X ds Y = true ↔ Every X ds Y := by
  induction Y generalizing ds with
  | top => exact iff_of_true rfl fun _ _ _ _ _ => .top
  | p | q =>
    apply iff_of_false (by intro h; cases h)
    intro h
    cases h.endless
  | meet A B ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp g
    rw [descend,Bool.and_eq_true,Every.meet,ih u,jh v]
  | arr A B _ ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp g
    rw [descend,Bool.and_eq_true,Every.arr,inspect_iff o u,ih v]

def reduce (q : Oracle) : Ty → Bool
  | .top | .p _ => true
  | .q _ => false
  | .meet A B => reduce q A && reduce q B
  | .arr X Y => descend (run q) false X [] Y

def ready (gate : Request → Bool) : Ty → Bool
  | .meet A B => ready gate A && ready gate B
  | .arr X Y => descend (guardFor gate) true X [] Y
  | _ => true

theorem reduce_iff (o : Valid gate q) (g : ready gate A = true) :
    reduce q A = true ↔ Common A := by
  induction A with
  | top => exact iff_of_true rfl fun _ _ _ => .top
  | p d => exact iff_of_true rfl fun _ _ f => characterization.mp f.hereditary d
  | q =>
    apply iff_of_false (by intro h; cases h)
    intro h
    exact has_lam_q (h identity (Nat.zero_lt_succ _) ⟨_,1,.refl,var_height _⟩)
  | meet A B ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
    rw [reduce,Bool.and_eq_true,meet_common,ih a,jh b]
  | arr X Y => exact (descend_iff o g).trans every_iff

theorem unrestricted (q : Oracle) (ok : ∀ D ys, q D ys = true ↔ Covers (goals D ys)) :
    reduce q A = true ↔ ∀ t, Closed t → Hereditary t → Has [] t A := by
  have ok' : Valid (fun _ => true) q := fun D ys _ => ok D ys
  have all (X : Ty) (ds : List Ty) (Y : Ty) :
      descend (guardFor (fun _ => true)) true X ds Y = true := by
    induction Y generalizing ds with
    | meet _ _ ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih _,jh _⟩
    | arr _ _ _ ih =>
      apply Bool.and_eq_true_iff.mpr
      exact ⟨by simp [inspect,guardFor,approved],ih _⟩
    | _ => rfl
  apply Iff.trans _ Coverage.common_iff
  apply reduce_iff ok'
  induction A with
  | meet _ _ ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih,jh⟩
  | arr X Y => exact all X [] Y
  | _ => rfl

def checkGoals : Oracle := fun X ys => covers (goals X ys)

theorem known : Valid fits checkGoals := fun _ _ h => covers_iff h

theorem decide_iff (g : ready fits A = true) :
    reduce checkGoals A = true ↔ ∀ t, Closed t → Hereditary t → Has [] t A :=
  (reduce_iff known g).trans Coverage.common_iff

def decideReady (A : Ty) (g : ready fits A = true) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (reduce checkGoals A = true) (decide_iff g)

end HP.Joint
