import HP.Solver

/-! Deterministic matching of concrete related endpoints.

    A positive relation has a terminal tag at every child. Separation makes
    that tag a key for the child. We therefore consume the right endpoint
    list by terminal key instead of trying every permutation. -/
namespace HP.Matching

open HP Ty Decision Fixed Constraint

def chain : Ty → Option (List Ty × Nat)
  | .q k => some ([], k)
  | .arr A B =>
      match chain B with
      | some (xs, k) => some (A :: xs, k)
      | none => none
  | _ => none

def pick (k : Nat) : List Ty → Option (Ty × List Ty)
  | [] => none
  | A :: As =>
      if Fixed.result A == k then some (A, As)
      else
        match pick k As with
        | none => none
        | some (B, Bs) => some (B, A :: Bs)

def matchAt (f : Ty → Ty → Bool) : List Ty → List Ty → Option (List Link)
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | B :: Bs, As =>
      match pick (Fixed.result B) As with
      | none => none
      | some (A, Rest) =>
          if f B A then
            match matchAt f Bs Rest with
            | none => none
            | some xs => some ((B,A) :: xs)
          else none

def linked : Nat → Nat → Ty → Ty → Bool
  | _, 0, X, Y => X == .top && Y == .top
  | w, d+1, X, Y =>
      match chain X, chain Y with
      | some (xs, k), some (ys, l) =>
          if k != l || xs.length != ys.length || decide (w < xs.length) then false
          else
            match matchAt (linked w d) xs ys with
            | none => false
            | some ls => Fixed.separated k ls
      | _, _ => false

theorem chain_arrows (xs : List Ty) (k : Nat) :
    chain (arrows xs (.q k)) = some (xs, k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [arrows_cons, chain, ih]

theorem chain_sound {X : Ty} {xs : List Ty} {k : Nat}
    (h : chain X = some (xs, k)) : X = arrows xs (.q k) := by
  induction X generalizing xs k with
  | top => cases h
  | q j =>
      simp only [chain, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | p d => cases h
  | meet A B ihA ihB => cases h
  | arr A B ihA ihB =>
      simp only [chain] at h
      split at h
      · rename_i hB
        cases h
        rw [arrows_cons]
        congr 1
        exact ihB hB
      · cases h

theorem pick_perm {k : Nat} {As : List Ty} {A : Ty} {Rest : List Ty}
    (h : pick k As = some (A, Rest)) : (A :: Rest).Perm As := by
  induction As generalizing A Rest with
  | nil => cases h
  | cons B Bs ih =>
      simp only [pick] at h
      split at h
      · rename_i e
        cases h
        exact .refl _
      · rename_i e
        cases z : pick k Bs with
        | none => simp [z] at h
        | some p =>
            obtain ⟨C, Cs⟩ := p
            simp [z] at h
            rcases h with ⟨rfl, rfl⟩
            have hp : (C :: Cs).Perm Bs := ih z
            exact (List.Perm.swap B C Cs).trans (List.Perm.cons B hp)

theorem pick_of_mem {k : Nat} {As : List Ty} {A : Ty}
    (hk : Fixed.result A = k) (hm : A ∈ As)
    (hu : ∀ B ∈ As, Fixed.result B = k → B = A) :
    ∃ Rest, pick k As = some (A, Rest) := by
  induction As generalizing A with
  | nil => simp at hm
  | cons B Bs ih =>
      by_cases e : Fixed.result B = k
      · have hBA : B = A := hu B (by simp) e
        subst A
        exact ⟨Bs, by rw [pick,if_pos (beq_iff_eq.mpr e)]⟩
      · have hA : A ∈ Bs := by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact (e hk).elim
          · exact hm
        have huBs : ∀ C ∈ Bs, Fixed.result C = k → C = A := by
          intro C hC hCk
          exact hu C (List.mem_cons_of_mem _ hC) hCk
        obtain ⟨Rest, hRest⟩ := ih hk hA huBs
        exact ⟨B :: Rest, by rw [pick,if_neg (fun h => e (beq_iff_eq.mp h)),hRest]⟩

theorem matchAt_of_links {f : Ty → Ty → Bool} {bs as : List Ty} {xs : List Link}
    (hfst : xs.map Prod.fst = bs) (hperm : (xs.map Prod.snd).Perm as)
    (hkey : ∀ x ∈ xs, Fixed.result x.1 = Fixed.result x.2)
    (hrel : ∀ x ∈ xs, f x.1 x.2 = true)
    (huniq : ∀ a ∈ as, ∀ b ∈ as, Fixed.result a = Fixed.result b → a = b) :
    matchAt f bs as = some xs := by
  induction bs generalizing as xs with
  | nil =>
      cases xs with
      | nil =>
          have eas : as = [] := List.perm_nil.mp hperm.symm
          subst as
          rfl
      | cons x xs => simp at hfst
  | cons B bs ih =>
      cases xs with
      | nil => simp at hfst
      | cons x xs =>
          cases x with
          | mk b a =>
              simp only [List.map_cons] at hfst
              have hb : b = B := (List.cons.inj hfst).1
              subst B
              have hfst := (List.cons.inj hfst).2
              have ha : a ∈ as := hperm.mem_iff.mp (by simp)
              have hba : Fixed.result b = Fixed.result a := hkey (b,a) (by simp)
              have hu : ∀ c ∈ as, Fixed.result c = Fixed.result b → c = a := by
                intro c hc hck
                exact huniq c hc a ha (hck.trans hba)
              obtain ⟨Rest, hpick⟩ := pick_of_mem hba.symm ha hu
              have hpickperm : (a :: Rest).Perm as := pick_perm hpick
              have htailperm : (xs.map Prod.snd).Perm Rest := by
                apply List.Perm.cons_inv
                exact hperm.trans hpickperm.symm
              have huniqRest : ∀ c ∈ Rest, ∀ d ∈ Rest,
                  Fixed.result c = Fixed.result d → c = d := by
                intro c hc d hd he
                apply huniq c (hpickperm.mem_iff.mp (List.mem_cons_of_mem _ hc))
                  d (hpickperm.mem_iff.mp (List.mem_cons_of_mem _ hd)) he
              have hkeyTail : ∀ x ∈ xs, Fixed.result x.1 = Fixed.result x.2 := by
                intro y hy
                exact hkey y (List.mem_cons_of_mem _ hy)
              have hrelTail : ∀ x ∈ xs, f x.1 x.2 = true := by
                intro y hy
                exact hrel y (List.mem_cons_of_mem _ hy)
              have hout := ih (as := Rest) (xs := xs) hfst htailperm
                hkeyTail hrelTail huniqRest
              have hhead := hrel (b,a) (by simp)
              cases as with
              | nil => cases hpick
              | cons A As =>
                  simp only [matchAt]
                  rw [hpick]
                  simp [hhead, hout]

theorem matchAt_links {f : Ty → Ty → Bool} {bs as : List Ty} {xs : List Link}
    (h : matchAt f bs as = some xs) :
    xs.map Prod.fst = bs ∧ (xs.map Prod.snd).Perm as ∧
      ∀ x ∈ xs, f x.1 x.2 = true := by
  induction bs generalizing as xs with
  | nil =>
      cases as with
      | nil => simp [matchAt] at h; cases h; simp
      | cons A As => simp [matchAt] at h
  | cons B bs ih =>
      cases as with
      | nil => simp [matchAt] at h
      | cons A As =>
          simp only [matchAt] at h
          cases z : pick (Fixed.result B) (A :: As) with
          | none => simp [z] at h
          | some p =>
              obtain ⟨C, Cs⟩ := p
              rw [z] at h
              simp at h
              split at h
              · simp at h
              · rename_i x ys hrec
                rcases h with ⟨e, hxs⟩
                cases hxs
                obtain ⟨hfst, hperm, hall⟩ := ih (as := Cs) (xs := ys) hrec
                refine ⟨?_, ?_, ?_⟩
                · simp [hfst]
                · exact (List.Perm.cons C hperm).trans (pick_perm z)
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · simpa using e
                  · exact hall _ hx

theorem shape_key {w d : Nat} {X Y : Ty} (h : Shape w d X Y) :
    Fixed.result X = Fixed.result Y := by
  cases h with
  | zero => rfl
  | next all s p len =>
      rw [Fixed.final_tag, Fixed.final_tag]

theorem shape_tags {w d : Nat} {X Y : Ty} (h : Shape w (d+1) X Y) :
    Fixed.result X ∈ X.tags ∧ Fixed.result Y ∈ Y.tags := by
  cases h with
  | next all s p len =>
      rw [Fixed.final_tag, Fixed.final_tag]
      exact ⟨result_mem _ _, result_mem _ _⟩

theorem shape_snd_unique {w d k : Nat} {xs ys : List Link}
    (all : ∀ x ∈ xs, Shape w d x.1 x.2) (s : Separate k xs)
    (p : ys.Perm xs) :
    ∀ a ∈ ys.map Prod.snd, ∀ b ∈ ys.map Prod.snd,
      Fixed.result a = Fixed.result b → a = b := by
  have sy : Separate k ys := s.perm p.symm
  intro a ha b hb e
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  have hx' := all x (p.mem_iff.mp hx)
  have hy' := all y (p.mem_iff.mp hy)
  cases d with
  | zero => exact hx'.rel.zero_eq.2.trans hy'.rel.zero_eq.2.symm
  | succ d =>
    have tx := (shape_tags hx').2
    have ty := (shape_tags hy').2
    exact congrArg Prod.snd (sy.overlap hx hy (List.mem_append_right _ tx)
      (List.mem_append_right _ (e.symm ▸ ty)))

theorem linked_iff : ∀ (w d : Nat) (X Y : Ty),
    linked w d X Y = true ↔ Constraint.Shape w d X Y := by
  intro w d
  induction d with
  | zero =>
      intro X Y
      constructor
      · intro h
        have hxy : X = .top ∧ Y = .top := by
          simpa [linked] using h
        rcases hxy with ⟨rfl, rfl⟩
        exact .zero
      · intro h
        cases h
        simp [linked]
  | succ d ih =>
      intro X Y
      constructor
      · intro h
        rw [linked] at h
        split at h
        case _ =>
          rename_i xs i ys j ex ey
          split at h
          · cases h
          rename_i ok
          simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,not_or,Decidable.not_not,
            Nat.not_lt] at ok
          obtain ⟨⟨rfl,_⟩,len⟩ := ok
          split at h
          · cases h
          rename_i zs eq
          obtain ⟨a,p,g⟩ := matchAt_links eq
          obtain ⟨vs,u,v⟩ := reorder p rfl
          rw [chain_sound ex,chain_sound ey,← a,← v]
          apply Shape.symm
          exact .next (fun z m => (ih _ _).mp (g z m))
            ((Fixed.separated_iff _ _).mp h) u.symm (by simpa only [← a,List.length_map] using len)
        case _ => cases h
      · intro h
        cases h.symm with
        | @next xs ys _ k all s p len =>
          have e := matchAt_of_links (f := linked w d) (xs := xs) rfl
            (p.symm.map Prod.snd) (fun z m => shape_key (all z m))
            (fun z m => (ih _ _).mpr (all z m)) (shape_snd_unique all s p)
          simp only [linked,chain_arrows,List.length_map,p.length_eq,bne_self_eq_false,
            decide_eq_false (Nat.not_lt_of_ge len),Bool.or_self, Bool.false_eq_true, if_false,e]
          exact (Fixed.separated_iff _ _).mpr s

end HP.Matching
