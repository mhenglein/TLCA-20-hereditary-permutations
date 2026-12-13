import HP.Transport
import HP.Basis

/-! A single compression must work simultaneously for every request.
    The permutation ensures that each binder gets just one child guide. -/
namespace HP.Deep
open Tm Decision Fixed

def Moves (n i : Nat) (p : Guide) (u t : Tm) :=
  ∀ (l : Bool) (Γ Δ : List Ty) (X X' Y Y' : Ty), Γ[i]? = some X → Δ[i]? = some X' →
    Adapt n l false p X X' → Adapt n (!l) true p Y Y' → Has Γ u Y → Has Δ t Y'

def order (m : Nat) (s : Nat → Guide) : Nat → Guide := fun i => s (m - (i+1))

theorem order_tail (m : Nat) (s : Nat → Guide) :
    tail (order (m+1) s) = order m s := by
  funext i
  simp [order,tail]

def args (s : Nat → Guide) (js : List Nat) : Nat → Guide := fun i => s (js[i]?.getD 0)

def Children (n : Nat) (s : Nat → Guide) : List Nat → List Tm → List Tm → Prop
  | [], [], [] => True
  | i::js, u::us, t::ts => Moves n i (s i) u t ∧ Children n s js us ts
  | _, _, _ => False

theorem Children.change (c : Children n s js us ts)
    (e : ∀ i ∈ js, s i = f i) : Children n f js us ts := by
  induction js generalizing us ts with
  | nil => cases us <;> cases ts <;> exact c
  | cons i js ih =>
    cases us with
    | nil => exact c
    | cons u us =>
      cases ts with
      | nil => exact c
      | cons t ts =>
        exact ⟨by rw [← e i List.mem_cons_self]; exact c.1,
          ih c.2 (fun j h => e j (List.mem_cons_of_mem _ h))⟩

def Compress (n i : Nat) (t : Tm) :=
  ∃ u p, Basis n 1 i u ∧ Moves n i p u t

theorem chooseChildren (c : PairwiseRel (Compress n) js ts) (u : js.Nodup) :
    ∃ us s, PairwiseRel (Basis n 1) js us ∧ Children n s js us ts := by
  induction c with
  | nil => exact ⟨[], fun _ => .cut 0, .nil,trivial⟩
  | @cons i t js ts x _ ih =>
    obtain ⟨a,p,h,v⟩ := x
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp u
    obtain ⟨us,s,g,w⟩ := ih nd
    refine ⟨a::us,fun j => if j=i then p else s j,.cons h g,by simpa using v,?_⟩
    exact w.change (fun j hj => (if_neg (show j ≠ i from fun e => ni (e ▸ hj))).symm)

def Slots (n : Nat) (l : Bool) (s : Nat → Guide) (js : List Nat) (m : Nat)
    (Γ Δ : List Ty) := ∀ j ∈ js, m ≤ j → ∃ D D', Γ[j-m]? = some D ∧ Δ[j-m]? = some D' ∧
      Adapt n (!l) false (s j) D D'

theorem Slots.push (v : Slots n l s js (m+1) Γ Δ) (x : Adapt n (!l) false (s m) A B) :
    Slots n l s js m (A::Γ) (B::Δ) := by
  intro j h b
  by_cases e : j = m
  · subst j
    exact ⟨_,_,by simp,by simp,x⟩
  obtain ⟨D,D',a,b',w⟩ := v j h (by omega)
  rw [show j-m=j-(m+1)+1 by omega]
  exact ⟨D,D',by simpa using a,by simpa using b',w⟩

theorem Children.apply (c : Children n s js us ts) (v : Slots n l s js 0 Γ Δ)
    (g : Spine (n+1) l Γ Δ (args s js) a b) :
    ∃ f, Spine (n+1) l Γ Δ f (apps a us) (apps b ts) := by
  induction js generalizing us ts a b with
  | nil =>
    cases us <;> cases ts <;> simp [Children] at c
    exact ⟨_,g⟩
  | cons i js ih =>
    cases us with
    | nil => cases c
    | cons u us =>
      cases ts with
      | nil => cases c
      | cons t ts =>
        obtain ⟨D,D',x,x',ad⟩ := v i List.mem_cons_self (Nat.zero_le _)
        have mv := c.1 (!l) Γ Δ D D'
        rw [Bool.not_not] at mv
        have next := g.app (u := u) (t := t) (fun A B y => mv A B x x' ad y)
        exact ih (us := us) (ts := ts) (a := app a u) (b := app b t) c.2
          (fun j hj => v j (List.mem_cons_of_mem _ hj)) next

end HP.Deep
