import HP.Carry

/-! Simultaneous compression for all slots, demands and permitted modes. -/
namespace HP.Joint
open Ty Tm Decision

theorem block (f : Slot s Γ i (n+1)) (a : m ≤ ts.length) (b : m ≤ us.length)
    (h : ∀ Δ : List Ty, Δ.length = m → (∀ X ∈ Δ, Limits s.flip false n X) →
      Aligned s (Δ ++ Γ) n (apps (var (i+m)) ts) (apps (var (i+m)) us)) :
    Agree s Γ (n+1) (branch i m ts) (branch i m us) := by
  induction m generalizing Γ i with
  | zero =>
    have z := h [] rfl (by simp)
    exact fun _ _ => ⟨carry z,carry z.symm⟩
  | succ m ih =>
    apply intro_agree f a b
    intro Y e
    have y := ih (f.shift Y) (by omega) (by omega) (by
      intro Δ le ok
      rw [← List.singleton_append,← List.append_assoc,show i+1+m=i+(m+1) by omega]
      apply h _ (by simp [le])
      intro T k
      simp only [List.mem_append,List.mem_singleton] at k
      rcases k with k | rfl
      · exact ok _ k
      · exact e)
    exact fun _ k => y _ k.up

def Representative (n i : Nat) (t : Tm) :=
  ∃ u, Compact n i u ∧ ∀ s Γ, Slot s Γ i n → Agree s Γ n u t

theorem descendants (h : PairwiseRel (Representative n) xs ts)
    (small : ∀ j ∈ xs, j < m) :
    ∃ us, PairwiseRel (Compact n) xs us ∧
      ∀ s Γ, (∀ j, j < m → Slot s.flip Γ j n) → ∀ f g, Aligned s Γ n f g →
        Aligned s Γ n (apps f us) (apps g ts) := by
  induction h with
  | nil => exact ⟨[],.nil,fun _ _ _ _ _ a => a⟩
  | @cons i t xs ts a _ ih =>
    obtain ⟨u,c,p⟩ := a
    obtain ⟨us,q,b⟩ := ih (fun _ e => small _ (by simp [e]))
    exact ⟨u::us,.cons c q,fun s Γ r _ _ w =>
      b s Γ r _ _ (.app w (p _ Γ (r _ (small i (by simp)))))⟩

/-- A single representative works even if each alternative uses a different
    head declaration and a different reason that compression is valid. -/
theorem shared (h : PS n i t) : Representative n i t := by
  induction n generalizing i t with
  | zero =>
    refine ⟨var i,rfl,?_⟩
    rintro s Γ ⟨X,_,g⟩ A b
    cases s with
    | flexible => exact (Nat.not_lt_zero _ b.1).elim
    | _ => exact (Nat.not_lt_zero _ g.1).elim
  | succ n ih =>
    obtain ⟨m,ts,w,xs,p,c⟩ := h
    suffices Representative (n+1) i (branch i m ts) by
      obtain ⟨u,g,b⟩ := this
      exact ⟨u,g,fun s Γ f A k => (b s Γ f A k).trans w.steps.typed.symm⟩
    have lt := c.length_eq.symm.trans (p.length_eq.trans List.length_range)
    by_cases e : m ≤ n
    · obtain ⟨us,q,g⟩ := descendants (m := m) (c.mono fun _ _ a => ih a)
        (fun _ a => List.mem_range.mp (p.mem_iff.mp a))
      refine ⟨branch i m us,.inr ⟨m,xs,us,e,p,q,rfl⟩,?_⟩
      intro s Γ f
      have lu := q.length_eq.symm.trans (p.length_eq.trans List.length_range)
      apply block f (by omega) (by omega)
      intro Δ len ok
      apply g
      · intro j a
        have b : j < Δ.length := by omega
        refine ⟨Δ[j],?_,ok _ (List.getElem_mem b)⟩
        rw [List.getElem?_append_left b,List.getElem?_eq_getElem b]
      · apply Aligned.var
        obtain ⟨X,v,a⟩ := f
        refine ⟨X,?_,a⟩
        rw [List.getElem?_append_right (by omega),show i+m-Δ.length=i by omega]
        exact v
    · refine ⟨cap i (n+1),.inl rfl,?_⟩
      intro s Γ f A b
      unfold cap
      constructor
      · exact fun x => overflow f (Nat.le_refl _) (by simp) (by omega) x b
      · exact fun x => overflow f (by omega) (by omega) (Nat.le_refl _) x b

end HP.Joint
