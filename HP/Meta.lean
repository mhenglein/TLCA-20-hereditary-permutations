import HP.Types

namespace HP

@[simp] theorem lookup_zero (A : Ty) (Γ : List Ty) : (A :: Γ)[0]? = some A := by simp
@[simp] theorem lookup_succ (A : Ty) (Γ : List Ty) (i : Nat) : (A :: Γ)[i+1]? = Γ[i]? := by simp

def LookupMap (r : Nat → Nat) (Γ Δ : List Ty) : Prop :=
  ∀ i A, Γ[i]? = some A → Δ[r i]? = some A

theorem lookupMap_lift (r : Nat → Nat) {Γ Δ : List Ty}
    (hr : LookupMap r Γ Δ) (T : Ty) :
    LookupMap (liftR r) (T::Γ) (T::Δ) := by
  intro i A hi
  cases i with
  | zero =>
      have hTA : T = A := by simpa using hi
      simp [liftR, hTA]
  | succ i =>
      simp only [liftR, push_succ, lookup_succ] at hi ⊢
      exact hr i A hi

theorem rename_has (r : Nat → Nat) {Γ Δ : List Ty}
    (hr : LookupMap r Γ Δ) (h : Has Γ m A) : Has Δ (ren r m) A := by
  induction h generalizing r Δ with
  | var hv => exact .var (hr _ _ hv)
  | lam hb ih =>
      exact .lam (ih (r := liftR r) (Δ := _)
        (lookupMap_lift r hr _))
  | app hm hn ihm ihn => exact .app (ihm (r := r) hr) (ihn (r := r) hr)
  | intro hm hn ihm ihn => exact .intro (ihm (r := r) hr) (ihn (r := r) hr)
  | fst hm ih => exact .fst (ih (r := r) hr)
  | snd hm ih => exact .snd (ih (r := r) hr)
  | top => exact .top
  | perm rel hb ih => exact .perm rel (ih (r := liftR r) (Δ := _)
      (lookupMap_lift r hr _))

theorem rename_succ (T : Ty) (h : Has Γ m A) :
    Has (T::Γ) (ren Nat.succ m) A := by
  apply rename_has (r := Nat.succ) (h := h)
  intro i A hi
  simpa using hi

def SubMap (Γ Δ : List Ty) (s : Nat → Tm) : Prop :=
  ∀ i A, Γ[i]? = some A → Has Δ (s i) A

theorem subMap_up {Γ Δ : List Ty} {s : Nat → Tm}
    (hs : SubMap Γ Δ s) (T : Ty) :
    SubMap (T::Γ) (T::Δ) (up s) := by
  intro i A hi
  cases i with
  | zero =>
      have hTA : T = A := by simpa using hi
      subst A
      exact .var (by simp)
  | succ i =>
      simp only [up, push_succ, lookup_succ] at hi ⊢
      exact rename_succ T (hs i A hi)

theorem sub_has (s : Nat → Tm) {Γ Δ : List Ty}
    (hs : SubMap Γ Δ s) (h : Has Γ m A) : Has Δ (sub s m) A := by
  induction h generalizing s Δ with
  | var hv => exact hs _ _ hv
  | lam hb ih => exact .lam (ih (s := up s) (subMap_up hs _))
  | app hm hn ihm ihn => exact .app (ihm (s := s) hs) (ihn (s := s) hs)
  | intro hm hn ihm ihn => exact .intro (ihm (s := s) hs) (ihn (s := s) hs)
  | fst hm ih => exact .fst (ih (s := s) hs)
  | snd hm ih => exact .snd (ih (s := s) hs)
  | top => exact .top
  | perm rel hb ih => exact .perm rel (ih (s := up s) (subMap_up hs _))

theorem subst_has {Γ : List Ty} {A B : Ty} {b a : Tm}
    (hb : Has (A::Γ) b B) (ha : Has Γ a A) :
    Has Γ (inst b a) B := by
  apply sub_has (s := push a Tm.var) (h := hb)
  intro i C hi
  cases i with
  | zero =>
      have hAC : A = C := by simpa using hi
      subst C
      exact ha
  | succ i =>
      simp only [push_succ, lookup_succ] at hi ⊢
      exact .var hi

inductive Proj : List Bool → Ty → Ty → Prop where
  | nil : Proj [] A A
  | fst : Proj p A C → Proj (true :: p) (.meet A B) C
  | snd : Proj p B C → Proj (false :: p) (.meet A B) C

theorem lam_arr_at' {Γ t C} (h : Has Γ t C) :
    ∀ {b p A B}, t = .lam b → Proj p C (.arr A B) → Has (A::Γ) b B := by
  intro b p A B ht hp
  induction h generalizing b p A B with
  | var hv => cases ht
  | lam hb =>
      cases ht
      cases hp
      exact hb
  | app hm hn => cases ht
  | intro hm hn ihm ihn =>
      cases ht
      cases hp with
      | fst hp => exact ihm rfl hp
      | snd hp => exact ihn rfl hp
  | fst hm ih => exact ih ht (.fst hp)
  | snd hm ih => exact ih ht (.snd hp)
  | top => cases hp
  | perm hr hb => cases hp

theorem has_lam_arr (h : Has Γ (.lam b) (.arr A B)) : Has (A::Γ) b B :=
  lam_arr_at' h rfl .nil

theorem beta_redex_forward' {Γ t C} (h : Has Γ t C) :
    ∀ {b a}, t = .app (.lam b) a → Has Γ (inst b a) C := by
  intro b a ht
  induction h generalizing b a with
  | var hv => cases ht
  | lam hb => cases ht
  | app hm hn ihm ihn =>
      cases ht
      exact subst_has (has_lam_arr hm) hn
  | intro hm hn ihm ihn => exact .intro (ihm ht) (ihn ht)
  | fst hm ih => exact .fst (ih ht)
  | snd hm ih => exact .snd (ih ht)
  | top => exact .top
  | perm hr hb ih => cases ht

theorem beta_redex_forward (h : Has Γ (.app (.lam b) a) C) :
    Has Γ (inst b a) C := beta_redex_forward' h rfl

theorem beta_forward' {Γ t A} (h : Has Γ t A) :
    ∀ {u}, Beta t u → Has Γ u A := by
  intro u hu
  induction h generalizing u with
  | var hv => cases hu
  | lam hb ih =>
      cases hu with
      | lam hred => exact .lam (ih hred)
  | app hm hn ihm ihn =>
      cases hu with
      | beta => exact subst_has (has_lam_arr hm) hn
      | left hred => exact .app (ihm hred) hn
      | right hred => exact .app hm (ihn hred)
  | intro hm hn ihm ihn => exact .intro (ihm hu) (ihn hu)
  | fst hm ih => exact .fst (ih hu)
  | snd hm ih => exact .snd (ih hu)
  | top => exact .top
  | perm rel hb ih =>
      cases hu with
      | lam hred => exact .perm rel (ih hred)

theorem beta_forward (h : Beta m n) (hm : Has Γ m A) : Has Γ n A :=
  beta_forward' hm h

theorem lam_p_at' {Γ t C} (h : Has Γ t C) :
    ∀ {b p d}, t = .lam b → Proj p C (.p d) →
      ∃ A B, Rel (d+1) A B ∧ Has (A::Γ) b B := by
  intro b p d ht hp
  induction h generalizing b p d with
  | var hv => cases ht
  | lam hb => cases ht; cases hp
  | app hm hn => cases ht
  | intro hm hn ihm ihn =>
      cases ht
      cases hp with
      | fst hp => exact ihm rfl hp
      | snd hp => exact ihn rfl hp
  | fst hm ih => exact ih ht (.fst hp)
  | snd hm ih => exact ih ht (.snd hp)
  | top => cases hp
  | perm hr hb =>
      cases ht
      cases hp with
      | nil => exact ⟨_, _, hr, hb⟩

theorem has_lam_p (h : Has Γ (.lam b) (.p d)) :
    ∃ A B, Rel (d+1) A B ∧ Has (A::Γ) b B :=
  lam_p_at' h rfl .nil

theorem lam_q_at' {Γ t C} (h : Has Γ t C) :
    ∀ {b p k}, t = .lam b → Proj p C (.q k) → False := by
  intro b p k ht hp
  induction h generalizing b p k with
  | var hv => cases ht
  | lam hb => cases ht; cases hp
  | app hm hn => cases ht
  | intro hm hn ihm ihn =>
      cases ht
      cases hp with
      | fst hp => exact ihm rfl hp
      | snd hp => exact ihn rfl hp
  | fst hm ih => exact ih ht (.fst hp)
  | snd hm ih => exact ih ht (.snd hp)
  | top => cases hp
  | perm hr hb => cases hp

theorem has_lam_q (h : Has Γ (.lam b) (.q k)) : False :=
  lam_q_at' h rfl .nil

end HP
