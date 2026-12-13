import HP.Intermediate

namespace HP.Constraint

open Tm Ty Decision Fixed

/-! A witness shape without a finite tag alphabet.  The width bound is kept,
    while tags are left symbolic. -/
inductive Shape (w : Nat) : Nat → Ty → Ty → Prop where
  | zero : Shape w 0 .top .top
  | next {xs ys : List Link} {d k : Nat} :
      (∀ x ∈ xs, Shape w d x.1 x.2) → Separate k xs → ys.Perm xs →
      xs.length ≤ w →
      Shape w (d+1) (arrows (ys.map Prod.snd) (.q k))
        (arrows (xs.map Prod.fst) (.q k))

theorem Shape.rel (h : Shape w d X Y) : Rel d X Y := by
  induction h with
  | zero => exact .zero
  | next all s p _ ih => exact .next ih s p

theorem Shape.symm (h : Shape w d X Y) : Shape w d Y X := by
  induction h with
  | zero => exact .zero
  | @next xs ys d k _ s p len ih =>
      let flip := fun x : Link => x.swap
      have e (x : Link) (i : Nat) : i ∈ tagsOf (flip x) ↔ i ∈ tagsOf x := by
        simp [tagsOf,flip,or_comm]
      have a := s.perm p.symm
      have c : Separate k (ys.map flip) := by
        constructor
        · intro x h b
          obtain ⟨y,u,rfl⟩ := List.mem_map.mp h
          exact a.1 y u ((e _ _).mp b)
        · apply List.pairwise_map.mpr
          exact a.2.imp fun t i u b => t i ((e _ _).mp u) ((e _ _).mp b)
      have m : ∀ z ∈ ys.map flip, Shape w d z.1 z.2 := by
        intro z u
        obtain ⟨x,g,rfl⟩ := List.mem_map.mp u
        exact ih x (p.mem_iff.mp g)
      have r := Shape.next m c (p.symm.map flip)
        (by rw [List.length_map,p.length_eq]; exact len)
      rw [List.map_map,List.map_map] at r
      exact r

theorem Shape.of_short (h : Short w K d X Y) : Shape w d X Y := by
  induction h with
  | zero => exact .zero
  | next all s p len _ ih => exact .next ih s p len

structure Meaning where
  out : Ty → Prop
  test : Ty → Prop

def offers (p : Ty → Prop) : Meaning :=
  ⟨p, fun A => ∀ B ∈ parts A, p B⟩

def demand (w : Nat) (body : Ty → Ty → Prop) : Ty → Prop
  | .top => True
  | .q _ => False
  | .meet A B => demand w body A ∧ demand w body B
  | .arr A B => body A B
  | .p d => ∃ X Y, Shape w (d+1) X Y ∧ body X Y

def meaning (w : Nat) : Tm → List Ty → Meaning
  | .var i, Γ => offers (fun A => A ∈ lookupParts Γ i)
  | .app f a, Γ =>
      offers (fun C => ∃ X Y, (meaning w f Γ).out (.arr X Y) ∧
        (meaning w a Γ).test X ∧ C ∈ parts Y)
  | .lam t, Γ =>
      ⟨fun _ => False, demand w (fun X => (meaning w t (X::Γ)).test)⟩

theorem meaning_pair (h : (meaning w t Γ).out A ∨ (meaning w t Γ).test A) :
    Has Γ t A := by
  induction t generalizing Γ A with
  | var i =>
      rcases h with h|h
      · change A ∈ lookupParts Γ i at h
        obtain ⟨X,m,e⟩ := List.mem_flatMap.mp h
        have v : Γ[i]? = some X := by simpa using m
        exact part_typed (.var v) e
      · change (∀ B ∈ parts A, B ∈ lookupParts Γ i) at h
        apply from_parts
        intro B e
        obtain ⟨X,m,g⟩ := List.mem_flatMap.mp (h B e)
        have v : Γ[i]? = some X := by simpa using m
        exact part_typed (.var v) g
  | app f a ihf iha =>
      rcases h with h|h
      · change ∃ X Y, (meaning w f Γ).out (.arr X Y) ∧
          (meaning w a Γ).test X ∧ A ∈ parts Y at h
        obtain ⟨X,Y,hf,ha,e⟩ := h
        exact part_typed (.app (ihf (A := .arr X Y) (Or.inl hf))
          (iha (A := X) (Or.inr ha))) e
      · change (∀ C ∈ parts A, ∃ X Y, (meaning w f Γ).out (.arr X Y) ∧
          (meaning w a Γ).test X ∧ C ∈ parts Y) at h
        apply from_parts
        intro C e
        obtain ⟨X,Y,hf,ha,g⟩ := h C e
        exact part_typed (.app (ihf (A := .arr X Y) (Or.inl hf))
          (iha (A := X) (Or.inr ha))) g
  | lam t ih =>
      rcases h with h|h
      · change False at h
        exact h.elim
      · change demand w (fun X => (meaning w t (X::Γ)).test) A at h
        induction A with
        | top => exact .top
        | q k => cases h
        | arr X Y =>
            change (meaning w t (X::Γ)).test Y at h
            exact .lam (ih (Γ := X::Γ) (A := Y) (Or.inr h))
        | meet X Y ihX ihY =>
            rw [demand] at h
            exact .intro (ihX h.1) (ihY h.2)
        | p d =>
            obtain ⟨X,Y,r,g⟩ := h
            exact .perm r.rel (ih (Γ := X::Γ) (A := Y) (Or.inr g))

theorem meaning_out_sound (h : (meaning w t Γ).out A) : Has Γ t A :=
  meaning_pair (Or.inl h)

theorem meaning_sound (h : (meaning w t Γ).test A) : Has Γ t A :=
  meaning_pair (Or.inr h)

theorem meaning_arr_out (head : Headed t)
    (h : (meaning w t Γ).test (.arr X Y)) :
    (meaning w t Γ).out (.arr X Y) := by
  cases t with
  | var i => simpa [meaning, offers, parts] using h
  | app f a => simpa [meaning, offers, parts] using h
  | lam b => exact False.elim head

theorem meaning_meet :
    (meaning w t Γ).test (.meet X Y) ↔
      (meaning w t Γ).test X ∧ (meaning w t Γ).test Y := by
  cases t <;> simp only [meaning,offers,parts,demand,List.forall_mem_append]

theorem meaning_top : (meaning w t Γ).test .top := by
  cases t <;> simp [meaning,offers,demand,parts]

theorem small_meaning (n : Normal t) (h : Small A w Γ t B) :
    (meaning w t Γ).test B := by
  induction h with
  | var within v =>
      rename_i B0 Γ0 i0
      change ∀ C ∈ parts B0, C ∈ lookupParts Γ0 i0
      intro C m
      exact List.mem_flatMap.mpr ⟨B0, by simp [v], m⟩
  | lam within h ih =>
      rename_i X0 Y0 Γ0 t0
      change demand w (fun X => (meaning w t0 (X::Γ0)).test) (.arr X0 Y0)
      change (meaning w t0 (X0::Γ0)).test Y0
      exact ih n
  | app hf ha ihf iha =>
      rename_i Γ0 f0 X0 Y0 t0
      rcases n with ⟨head, nf, na⟩
      change ∀ C ∈ parts Y0, ∃ U V, (meaning w f0 Γ0).out (.arr U V) ∧
        (meaning w t0 Γ0).test U ∧ C ∈ parts V
      intro C m
      have hfout : (meaning w f0 Γ0).out (.arr X0 Y0) :=
        meaning_arr_out head (ihf nf)
      exact ⟨X0,Y0,hfout,iha na,m⟩
  | intro within hx hy ihx ihy =>
      rename_i X0 Y0 Γ0 t0
      exact meaning_meet.mpr ⟨ihx n,ihy n⟩
  | fst h ih =>
      rename_i Γ0 t0 X0 Y0
      exact (meaning_meet.mp (ih n)).1
  | snd h ih =>
      rename_i Γ0 t0 X0 Y0
      exact (meaning_meet.mp (ih n)).2
  | top => exact meaning_top
  | perm within r h ih =>
      rename_i d0 X0 Y0 Γ0 t0
      change ∃ X Y, Shape w (d0+1) X Y ∧
        (meaning w t0 (X::Γ0)).test Y
      exact ⟨_,_,Shape.of_short r,ih n⟩

theorem meaning_complete (n : Normal t) (h : Has [] t A) :
    (meaning (width t A) t []).test A := by
  exact small_meaning n ((intermediate_iff n).mp h)

end HP.Constraint
