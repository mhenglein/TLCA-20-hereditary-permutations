import HP.Track

/-! A finite set of protected arrow keys suffices for a whole normal derivation. -/
namespace HP.Fixed
open Tm Ty Decision

def Sufficient (L : Menu) (w K : Nat) :=
  ∀ {d X Y}, Short w K d X Y → (X,Y) ∈ L d

def Limited (m : Nat) (Γ : List Ty) := ∀ X ∈ Γ, breadth X ≤ m

theorem Limited.push (g : Limited m Γ) (h : breadth X ≤ m) : Limited m (X::Γ) := by
  intro Y e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  exact g _ e

def pay (m : Nat) : Tm → Nat
  | .var _ => 0
  | .lam t => price m t + 1
  | .app f u => price m f + price m u + 1

theorem price_eq (m : Nat) (t : Tm) : price m t = m * pay m t := by
  cases t <;> simp [price,pay]

def SupplyPlan (L : Menu) (b w m : Nat) (t : Tm) (Γ : List Ty) :=
  ∀ A, Has Γ t A → ∀ B ∈ parts A, breadth B ≤ m ∧
    Plan w (pay m t) (fun C => parts (thin b C B) ⊆ (run L t (Γ.map (thin b C))).out)

def DemandPlan (L : Menu) (b w m : Nat) (t : Tm) (Γ : List Ty) :=
  ∀ A, breadth A ≤ m → Has Γ t A →
    Plan w (price m t) (fun C => (run L t (Γ.map (thin b C))).test (thin b C A) = true)

theorem together (s : SupplyPlan L b w m t Γ) (h : Has Γ t A) :
    Plan w (breadth A * pay m t)
      (fun C => parts (thin b C A) ⊆ (run L t (Γ.map (thin b C))).out) := by
  induction A with
  | top => exact free fun _ _ => List.nil_subset _
  | meet X Y ih jh =>
    rw [breadth,Nat.add_mul]
    apply (ih (.fst h)).both (jh (.snd h))
    intro C a e
    rw [thin,parts]
    exact List.append_subset.mpr ⟨a,e⟩
  | _ =>
    exact (s _ h _ List.mem_cons_self).2.weaken
      (by simpa using Nat.mul_le_mul_right (pay m t) (breadth_pos _))

theorem requested (s : SupplyPlan L b w m t Γ) (u : Headed t) : DemandPlan L b w m t Γ := by
  intro A z h
  rw [price_eq]
  apply ((together s h).weaken (Nat.mul_le_mul_right _ z)).change
  intro C a
  have e : supply (run L t (Γ.map (thin b C))).out (thin b C A) = true :=
    List.all_eq_true.mpr fun _ q => List.contains_iff_mem.mpr (a q)
  cases t with
  | lam => cases u
  | _ => exact e

theorem var_plan (g : Limited m Γ) : SupplyPlan L b w m (.var i) Γ := by
  intro A h B e
  rcases origins h e with ⟨_,X,z,v,k⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
  refine ⟨Nat.le_trans (breadth_parts k) (g _ (List.mem_of_getElem? v)),free ?_⟩
  intro C _ Z d
  exact List.mem_flatMap.mpr ⟨thin b C X,by simp [v],thin_parts k d⟩

theorem app_plan (pos : 0 < m) (s : SupplyPlan L b w m f Γ) (a : DemandPlan L b w m u Γ) :
    SupplyPlan L b w m (.app f u) Γ := by
  intro A h B e
  rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,X,Y,z,hf,hu,k⟩|⟨_,z⟩ <;> cases z
  obtain ⟨le,r⟩ := s _ hf _ List.mem_cons_self
  rw [breadth] at le
  refine ⟨Nat.le_trans (breadth_parts k) (by omega),?_⟩
  have l : pay m f ≤ price m f := by
    rw [price_eq]
    simpa using Nat.mul_le_mul_right (pay m f) (show 1 ≤ m from pos)
  have both := (r.weaken l).both (a X (by omega) hu) (fun _ v g => And.intro v g)
  apply both.mark (key X Y)
  intro C keep _ q Z d
  obtain ⟨i,j⟩ := q
  rw [thin_arr keep] at i
  exact consume_mem.mpr ⟨_,_,i List.mem_cons_self,j,thin_parts k d⟩

theorem intro_plan (vL : Valid L) (full : Sufficient L w (b+w)) (pos : 0 < m) (g : Limited m Γ)
    (ih : ∀ Δ, Limited m Δ → DemandPlan L b w m t Δ)
    (h : Has Γ (.lam t) A) (z : breadth A ≤ m) :
    Plan w (breadth A * (price m t + 1))
      (fun C => (run L (.lam t) (Γ.map (thin b C))).test (thin b C A) = true) := by
  induction A with
  | top => exact free fun _ _ => rfl
  | q => exact (has_lam_q h).elim
  | meet X Y u v =>
    rw [breadth,Nat.add_mul]
    rw [breadth] at z
    apply (u (.fst h) (by omega)).both (v (.snd h) (by omega))
    intro C a e
    exact Bool.and_eq_true_iff.mpr ⟨a,e⟩
  | arr X Y =>
    rw [breadth] at z
    have q := ih _ (g.push (X := X) (by omega)) Y (by omega) (has_lam_arr h)
    apply Plan.weaken _ (show price m t + 1 ≤ breadth (.arr X Y) * (price m t + 1) by
      simpa using Nat.mul_le_mul_right (price m t + 1) (breadth_pos (.arr X Y)))
    apply q.mark (key X Y)
    intro C a _ e
    rw [thin_arr a]
    exact e
  | p d =>
    obtain ⟨X,Y,r,k⟩ := has_lam_p h
    obtain ⟨u,v⟩ := breadth_link r
    change Plan w (1 * (price m t + 1)) _
    rw [Nat.one_mul]
    apply (ih _ (g.push (X := X) (by omega)) Y (by omega) k).mark (result X)
    intro C a len e
    change introTest (gate L (Γ.map (thin b C)) t) (fun Z => (run L t (Z::Γ.map (thin b C))).test) (.p d) = true
    rw [introTest,List.any_eq_true]
    have z := shrink_link (b := b) r a len
    have y := (run_sound vL t (thin b C X::Γ.map (thin b C))).2 (thin b C Y) e
    have ok := possible_link (vL _ _ _ (full z)) y
    unfold gate
    rw [if_pos ok]
    exact ⟨_,full z,e⟩

theorem replay (vL : Valid L) (full : Sufficient L w (b+w)) (pos : 0 < m) (n : Normal t) :
    ∀ Γ, Limited m Γ → (Headed t → SupplyPlan L b w m t Γ) ∧ DemandPlan L b w m t Γ := by
  induction t with
  | var =>
    intro Γ g
    exact ⟨fun _ => var_plan g,requested (var_plan g) trivial⟩
  | app f u ih jh =>
    intro Γ g
    obtain ⟨q,r,s⟩ := n
    have e := app_plan pos ((ih r Γ g).1 q) (jh s Γ g).2
    exact ⟨fun _ => e,requested e trivial⟩
  | lam t ih =>
    intro Γ g
    refine ⟨fun h => False.elim h,?_⟩
    intro A z h
    exact (intro_plan vL full pos g (fun Δ v => (ih n Δ v).2) h z).weaken
      (Nat.mul_le_mul_right _ z)

def width (t : Tm) (A : Ty) := (locks A).length + price (breadth A) t

theorem complete (vL : Valid L) (full : Sufficient L (width t A) (bound A + width t A))
    (n : Normal t) (h : Has [] t A) : (run L t []).test A = true := by
  obtain ⟨D,len,r⟩ := (replay vL full (breadth_pos A) n [] (by simp [Limited])).2
    A (Nat.le_refl _) h
  have s : locks A ⊆ locks A ++ D := fun _ e => List.mem_append_left _ e
  have e := r (locks A ++ D) (fun _ v => List.mem_append_right _ v)
    (by rw [List.length_append,width]; omega)
  simpa only [List.map_nil,fixed s (Nat.le_refl _)] using e

end HP.Fixed
