import HP.Solver

/-! A normal form that tests the witness relation itself. -/
namespace HP.Constraint.Example
open Decision Tm Ty

def eta := lam (lam (app (var 1) (var 0)))

/-- One application exposes both ends. The domain must be demanded
    whole, and the codomain must have just one component. -/
theorem eta_iff (a : X ∈ parts X) (b : parts Y = [Y]) :
    Has [] eta (.arr (.arr X Y) (.p d)) ↔ Rel (d+1) X Y := by
  constructor
  · intro h
    obtain ⟨U,V,s,t⟩ := has_lam_p (has_lam_arr h)
    have g : parts U = [U] ∧ parts V = [V] := by
      cases s; exact ⟨Deep.chain_parts ..,Deep.chain_parts ..⟩
    have e : V ∈ parts V := by rw [g.2]; exact List.mem_cons_self
    rcases origins t e with ⟨_,_,z,_⟩|⟨_,_,D,E,z,u,v,p⟩|⟨_,z⟩ <;> cases z
    rcases origins u (B := .arr D E) List.mem_cons_self with
      ⟨_,F,z,l,m⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    have f : .arr X Y = F := Option.some.inj l
    subst F
    have r : Ty.arr D E = .arr X Y := List.mem_singleton.mp m
    cases r
    rw [b] at p
    cases List.mem_singleton.mp p
    rcases origins v a with ⟨_,W,z,j,w⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    have m : U = W := Option.some.inj j
    subst W
    rw [g.1] at w
    cases List.mem_singleton.mp w
    exact s
  · intro r
    exact .lam (.perm r (.app (.var rfl) (.var rfl)))

def chain (i j k : Nat) := arr (q i) (arr (q j) (q k))
def target (i j k d : Nat) := arr (arr (chain i j k) (chain j i k)) (p d)

theorem swap_link :
    Rel (d+1) (chain i j k) (chain j i k) ↔
      0 < d ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  constructor
  · intro h
    generalize g : chain i j k = X at h
    generalize e : chain j i k = Y at h
    cases h with
    | @next xs ys _ l t s _ =>
      have z := arrows_inj (as := [.q j,.q i]) e
      cases z.2
      cases xs with
      | nil => cases z.1
      | cons x xs =>
        cases xs with
        | nil => simp at z
        | cons y xs =>
          have u := (List.cons.inj z.1)
          have a : x.1 = .q j := u.1.symm
          have b : y.1 = .q i := (List.cons.inj u.2).1.symm
          have jx : j ∈ tagsOf x := List.mem_append_left _ (by rw [a]; exact List.mem_cons_self)
          have iy : i ∈ tagsOf y := List.mem_append_left _ (by rw [b]; exact List.mem_cons_self)
          have r : y ∈ y::xs := List.mem_cons_self
          refine ⟨?_,?_,?_,?_⟩
          · cases d with
            | succ => exact Nat.zero_lt_succ _
            | zero =>
              have v := (t x List.mem_cons_self).zero_eq.1
              rw [a] at v; cases v
          · intro eq
            exact (List.pairwise_cons.mp s.2).1 y r j jx (eq ▸ iy)
          · intro eq
            exact s.1 y (List.mem_cons_of_mem _ r) (eq ▸ iy)
          · intro eq
            exact s.1 x List.mem_cons_self (eq ▸ jx)
  · rintro ⟨dpos,ij,ik,jk⟩
    let a : Link := (.q j,.q j)
    let b : Link := (.q i,.q i)
    have tags (m : Nat) : Rel d (.q m) (.q m) := by
      cases d with
      | zero => cases dpos
      | succ => exact .next (xs := []) (ys := []) (by simp) (by simp [Separate]) (.refl _)
    have rel : ∀ x ∈ [a,b], Rel d x.1 x.2 := by
      intro x e
      rcases List.mem_cons.mp e with rfl | e
      · exact tags j
      · cases List.mem_singleton.mp e; exact tags i
    have s : Separate k [a,b] := by
      simp [Separate,List.pairwise_cons,tagsOf,a,b,Ty.tags,
        Ne.symm ik,Ne.symm jk,Ne.symm ij]
    exact .next rel s (List.Perm.swap a b [])

theorem swap_test :
    test eta (target i j k d) = true ↔ 0 < d ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have n : Fixed.Normal eta := ⟨trivial,trivial,trivial⟩
  exact (test_iff n).trans ((eta_iff (X := chain i j k) (Y := chain j i k)
    List.mem_cons_self rfl).trans swap_link)

end HP.Constraint.Example
