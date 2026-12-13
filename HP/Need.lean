import HP.Decide

/-! A fixed nested p₂ judgment can require arbitrarily large link witnesses. -/
namespace HP.Decision.Need
open Tm Ty

def input := Ty.arr .top (.arr (.p 0) (.q 1))
def goal := Ty.arr input (.p 1)
def body (r : Nat) := app (app (var 2) (var 1)) (cap 0 (r+1))
def term (r : Nat) := lam (lam (lam (body r)))
def witness (r : Nat) := Ty.arr (row 0 (r+1)) (.q 1)

theorem witness_link (r : Nat) : Rel 2 (witness r) (witness r) := by
  let x : Link := (row 0 (r+1),row 0 (r+1))
  have p : ∀ z ∈ [x], Rel 1 z.1 z.2 := by
    intro z e
    cases List.mem_singleton.mp e
    exact row_link _ _
  have s : Separate 1 [x] := by simp [Separate,tagsOf,x,row_tags]
  exact Rel.next p s (List.Perm.refl _)

theorem slots_eq (n : Nat) : Coverage.slots n = row 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Coverage.slots,row,ih]

theorem child_first (r : Nat) :
    Has (row 0 (r+1)::Γ) (cap 0 (r+1)) (.p 0) := by
  let ts := (List.range (r+1)).map Tm.var
  have h : (row 0 r::row 0 (r+1)::Γ)[1]? = some (Coverage.slots (ts.length+0)) := by
    simp [slots_eq,ts]
  have b := Coverage.fit (j := 1) (ts := ts) (r := 0) r h
  rw [slots_eq, Nat.add_zero] at b
  unfold cap branch
  rw [show 1+r=r+1 by omega] at b
  rw [Nat.zero_add]
  exact .perm (row_link 0 r) b

theorem typed (r : Nat) : Has [] (term r) goal :=
  .lam (.perm (witness_link r) (.lam
    (.app (.app (.var (by rfl)) .top) (child_first r))))

theorem finite (r : Nat) : Closed (term r) ∧ FiniteHP (term r) := by
  have c : Compact (r+1) 0 (cap 0 (r+1)) := .inl rfl
  have v : Height (r+2) 1 (var 1) := ⟨0,[],.neu .refl,[],.nil,.nil⟩
  have p : [1,0].Perm (List.range 2) := .swap 0 1 []
  have a := branch_valid (i := 0) (n := r+1) (us := [var 1,cap 0 (r+1)])
    p (.cons ⟨v,fun _ a => a⟩ (.cons c.valid .nil))
  exact ⟨a.2 _ (by decide),_,_,.refl,a.1⟩

theorem force_child (h : Has [D,Y,input] (body r) (arrows xs (.q k))) :
    Has [D,Y,input] (cap 0 (r+1)) (.p 0) := by
  have e : arrows xs (.q k) ∈ parts (arrows xs (.q k)) := by
    cases xs <;> exact List.mem_cons_self
  rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,X,T,z,a,b,_⟩|⟨_,z⟩ <;> cases z
  rcases origins a (B := .arr X T) List.mem_cons_self with
    ⟨_,_,z,_⟩|⟨_,_,V,W,z,d,_,f⟩|⟨_,z⟩ <;> cases z
  rcases origins d (B := .arr V W) List.mem_cons_self with
    ⟨_,U,z,u,g⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
  have e : input = U := by simpa using u
  subst U
  have j : Ty.arr V W = input := List.mem_singleton.mp g
  unfold input at j
  cases j
  have k : Ty.arr X T = .arr (.p 0) (.q 1) := List.mem_singleton.mp f
  cases k
  exact b

theorem child_needs (h : Has (D::Γ) (cap 0 (r+1)) (.p 0)) : r+1 ≤ span D := by
  apply Nat.le_of_not_lt
  intro b
  exact reject (i := 0) (Γ := D::Γ) (X := D) (m := r)
    (ts := (List.range (r+1)).map Tm.var) rfl (by simpa using b) h

/-- This quantifies over every valid outer witness, even a nonminimal one. -/
theorem necessary (p : Rel 2 Y Z) (h : Has [Y,input] (lam (body r)) Z) :
    r+2 ≤ span Z := by
  cases p with
  | @next xs ys _ k _ _ _ =>
    cases xs with
    | nil => exact (has_lam_q h).elim
    | cons x xs =>
      have b := child_needs (force_child (has_lam_arr h))
      rw [List.map_cons,arrows_cons,span]
      omega

/-- A single closed target and arbitrarily large *necessary* witnesses.
    These positive inputs do not disprove a bound on negative examples. -/
theorem unbounded (n : Nat) :
    Closed (term n) ∧ FiniteHP (term n) ∧ Has [] (term n) goal ∧
    ∀ Y Z, Rel 2 Y Z → Has [Y,input] (lam (body n)) Z → n < span Z :=
  ⟨(finite n).1,(finite n).2,typed n,fun _ _ p h =>
    Nat.lt_of_succ_lt (necessary p h)⟩

end HP.Decision.Need
