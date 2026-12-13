import HP.Under
import HP.KeyMatch

/-! A symbolic, backtracking matcher for one pair of shape endpoints.

    Consume one domain on the left at a time. Choose a distinct
    candidate value on the right, remove just one occurrence and check
    the resulting edge. Prune infeasible stores before the remaining
    domains. Equal occurrences lead to identical subproblems.
-/
namespace HP.Matching.Edge

open HP Ty Decision Fixed
open HP.Constraint

def matchAt (b : Nat) (edge : Ty → Ty → Check) (k : Nat) :
    List Ty → List Ty → List Link → Check
  | [], [], acc => apart k acc.reverse
  | X :: Xs, Ys, acc =>
      fun cont => anyOf Ys.eraseDups fun Y =>
        edge X Y (viable b (matchAt b edge k Xs (Ys.erase Y) ((X,Y) :: acc) cont))
  | [], _::_, _ => fun _ => reject

def connectWith (b : Nat) : Nat → Nat → Ty → Ty → Check
  | _, 0, X, Y => fun cont => unify X .top (unify Y .top cont)
  | w, d+1, X, Y =>
      match chain X, chain Y with
      | some (xs, k), some (ys, l) =>
          if _ : xs.length ≤ w then
            if _ : ys.length ≤ w then
              if _ : Fixed.arity X = Fixed.arity Y then
                fun cont => unify (.q k) (.q l)
                  (matchAt b (connectWith b w d) k xs ys [] cont)
              else fun _ => reject
            else fun _ => reject
          else fun _ => reject
      | _, _ => fun _ => reject

def Matched (w d k : Nat) (xs ys : List Ty) (acc : List Link) : Env → Prop :=
  fun ρ => ∃ zs : List Link,
    zs.map Prod.fst = xs ∧
    (zs.map Prod.snd).Perm ys ∧
    Separate (ρ k) ((acc.reverse ++ zs).map (pair ρ)) ∧
    ∀ z ∈ zs, Shape w d (val ρ z.1) (val ρ z.2)

private theorem fits_arrows {xs : List Ty} {k : Nat}
    (h : Fits n (arrows xs (.q k))) : FitsAll n xs ∧ k < n := by
  induction xs with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro A e; cases e
      · exact h k (by simp [Ty.tags])
  | cons x xs ih =>
      rw [arrows_cons] at h
      have u := h.split
      obtain ⟨v, q⟩ := ih u.2
      refine ⟨?_, q⟩
      intro A e
      rcases List.mem_cons.mp e with rfl | e
      · exact u.1
      · exact v A e

theorem chain_fits (h : Fits n X) (e : chain X = some (xs, k)) :
    FitsAll n xs ∧ k < n := by
  have q : X = arrows xs (.q k) := chain_sound e
  rw [q] at h
  exact fits_arrows h

theorem arity_arrows (xs : List Ty) (k : Nat) :
    Fixed.arity (arrows xs (.q k)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [arrows_cons, Fixed.arity, ih]

theorem shape_arity_bound (h : Shape w (d+1) A B) :
    Fixed.arity A = Fixed.arity B ∧ Fixed.arity A ≤ w ∧ Fixed.arity B ≤ w := by
  cases h with
  | @next xs ys d k all sep perm width =>
      simp [arity_arrows, perm.length_eq, width]

theorem shape_chain_data
    (h : Shape w (d+1) (val ρ X) (val ρ Y))
    (ex : chain X = some (xs, k)) (ey : chain Y = some (ys, l)) :
    Fixed.arity X = Fixed.arity Y ∧ xs.length ≤ w ∧ ys.length ≤ w := by
  have qx : X = arrows xs (.q k) := chain_sound ex
  have qy : Y = arrows ys (.q l) := chain_sound ey
  subst X
  subst Y
  rw [val_chain, val_chain] at h
  have data := shape_arity_bound h
  refine ⟨?_, ?_, ?_⟩
  · simpa [arity_arrows] using data.1
  · simpa [arity_arrows] using data.2.1
  · simpa [arity_arrows] using data.2.2

private theorem matched_ready
    {acc : List Link}
    (hxs : FitsAll n xs) (hys : FitsAll n ys)
    (hacc : ∀ z ∈ acc, Ready n z)
    {zs : List Link} (hf : zs.map Prod.fst = xs)
    (hp : (zs.map Prod.snd).Perm ys) :
    ∀ z ∈ acc.reverse ++ zs, Ready n z := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hacc z (List.mem_reverse.mp hz)
  · constructor
    · apply hxs z.1
      rw [← hf]
      exact List.mem_map_of_mem hz
    · apply hys z.2
      apply hp.mem_iff.mp
      exact List.mem_map_of_mem hz

theorem matched_stable
    {acc : List Link}
    (hk : k < n) (hxs : FitsAll n xs) (hys : FitsAll n ys)
    (hacc : ∀ z ∈ acc, Ready n z) :
    Stable n (Matched w d k xs ys acc) := by
  intro ρ σ e
  constructor
  · rintro ⟨zs, hf, hp, hs, hall⟩
    have hr := matched_ready hxs hys hacc hf hp
    refine ⟨zs, hf, hp, ?_, ?_⟩
    · rw [← e k hk, ← agree_list e hr]
      exact hs
    · intro z hz
      have f1 := (matched_ready hxs hys hacc hf hp z
        (List.mem_append_right _ hz)).1
      have f2 := (matched_ready hxs hys hacc hf hp z
        (List.mem_append_right _ hz)).2
      have e1 := agree_val e f1
      have e2 := agree_val e f2
      have q := hall z hz
      rw [e1, e2] at q
      exact q
  · rintro ⟨zs, hf, hp, hs, hall⟩
    have hr := matched_ready hxs hys hacc hf hp
    refine ⟨zs, hf, hp, ?_, ?_⟩
    · rw [← e k hk, ← agree_list e hr] at hs
      exact hs
    · intro z hz
      have f1 := (matched_ready hxs hys hacc hf hp z
        (List.mem_append_right _ hz)).1
      have f2 := (matched_ready hxs hys hacc hf hp z
        (List.mem_append_right _ hz)).2
      have e1 := agree_val e f1
      have e2 := agree_val e f2
      have q := hall z hz
      rw [← e1, ← e2] at q
      exact q

private theorem matched_empty_left {Y : Ty} {Ys : List Ty} {acc : List Link}
    (h : Matched w d k [] (Y :: Ys) acc ρ) : False := by
  obtain ⟨zs, hf, hp, _, _⟩ := h
  cases zs with
  | cons => cases hf
  | nil => cases hp.length_eq

private theorem matched_empty_right {X : Ty} {Xs : List Ty} {acc : List Link}
    (h : Matched w d k (X :: Xs) [] acc ρ) : False := by
  obtain ⟨zs, hf, hp, _, _⟩ := h
  have hz : zs.length = 0 := by simpa using hp.length_eq
  have hz' : zs = [] := List.eq_nil_of_length_eq_zero hz
  subst zs
  simp at hf

theorem matchAt_spec
    (edge : Ty → Ty → Check)
    (edge_ok : ∀ U V, Fits n U → Fits n V →
      Under b n (edge U V) (fun ρ => Shape w d (val ρ U) (val ρ V)))
    (hk : k < n) (xs ys : List Ty) (acc : List Link)
    (hxs : FitsAll n xs) (hys : FitsAll n ys)
    (hacc : ∀ z ∈ acc, Ready n z)
    (Q : Env → Prop) (hq : Stable n Q)
    (cont : Job) (hc : Spec n cont Q) (fix : ∀ ρ, Q ρ → Fixes b ρ) :
    Spec n (matchAt b edge k xs ys acc cont)
      (fun ρ => Matched w d k xs ys acc ρ ∧ Q ρ) := by
  induction xs generalizing ys acc Q with
  | nil =>
      cases ys with
      | nil =>
          rw [matchAt]
          have ha := apart_ok hk (fun z hz => hacc z (List.mem_reverse.mp hz))
          have hs := ha cont Q hq hc
          apply hs.change
          intro ρ
          constructor
          · rintro ⟨sep, q⟩
            refine ⟨?_, q⟩
            refine ⟨[], rfl, .nil, ?_, ?_⟩
            · simpa using sep
            · simp
          · rintro ⟨⟨zs, hf, hp, sep, hall⟩, q⟩
            have hz : zs = [] := by
              apply List.eq_nil_of_length_eq_zero
              simpa using congrArg List.length hf
            subst zs
            exact ⟨by simpa using sep, q⟩
      | cons Y Ys =>
          rw [matchAt]
          exact impossible (fun _ h => matched_empty_left h.1)
  | cons X Xs ih =>
      cases ys with
      | nil =>
          rw [matchAt]
          apply impossible
          intro ρ h
          exact (matched_empty_right (w := w) (d := d) (k := k)
            (ρ := ρ) h.1).elim
      | cons Y Ys =>
          rw [matchAt]
          have hY : ∀ Z ∈ Y :: Ys, Fits n Z := by
            intro Z hz
            exact hys Z hz
          have branch : ∀ Z ∈ (Y :: Ys).eraseDups,
              Spec n
                (edge X Z
                  (viable b (matchAt b edge k Xs ((Y :: Ys).erase Z) ((X,Z) :: acc) cont)))
                (fun ρ =>
                  Shape w d (val ρ X) (val ρ Z) ∧
                  (Matched w d k Xs ((Y :: Ys).erase Z) ((X,Z) :: acc) ρ ∧ Q ρ)) := by
            intro Z hz
            have hZ := List.mem_eraseDups.mp hz
            have he := edge_ok X Z (hxs X List.mem_cons_self) (hY Z hZ)
            have hrest : FitsAll n ((Y :: Ys).erase Z) := by
              intro A hA
              have take := Decision.take_label hZ
              exact hys A (take.mem_iff.mpr (by simp [hA]))
            have hxs' : FitsAll n Xs := by
              intro A hA
              exact hxs A (List.mem_cons_of_mem _ hA)
            have hacc' : ∀ z ∈ (X,Z) :: acc, Ready n z := by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact ⟨hxs X List.mem_cons_self, hY Z hZ⟩
              · exact hacc z hz
            have hr := ih (ys := (Y :: Ys).erase Z) (acc := (X,Z) :: acc)
              hxs' hrest hacc' Q hq hc fix
            have hp' := matched_stable (w := w) (d := d) hk hxs' hrest hacc'
            have hmp : Stable n
                (fun ρ => Matched w d k Xs ((Y :: Ys).erase Z) ((X,Z) :: acc) ρ ∧
                  Q ρ) :=
              hp'.and hq
            have keep ρ (a : Matched w d k Xs ((Y :: Ys).erase Z) ((X,Z) :: acc) ρ ∧ Q ρ) :=
              fix ρ a.2
            have u := viable_ok (b := b) _ _ hmp hr keep
            exact he _ _ hmp (u.change fun _ => ⟨And.right,fun a => ⟨trivial,a⟩⟩) keep
          apply (any_spec branch).change
          intro ρ
          simp only [List.mem_eraseDups]
          constructor
          · rintro ⟨Z, hZ, eZ, ⟨rest, hrestf, hrestp, hsep, hrestall⟩, q⟩
            refine ⟨?_, q⟩
            refine ⟨(X,Z) :: rest, ?_, ?_, ?_, ?_⟩
            · simp [hrestf]
            · have take := Decision.take_label hZ
              exact (List.Perm.cons Z hrestp).trans take.symm
            · simpa [List.reverse_cons, List.append_assoc] using hsep
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact eZ
              · exact hrestall z hz
          · rintro ⟨⟨zs, hfst, hperm, hsep, hall⟩, q⟩
            cases zs with
            | nil => simp at hfst
            | cons z rest =>
                simp only [List.map_cons] at hfst
                obtain ⟨hzx, hrestf⟩ := List.cons.inj hfst
                rcases z with ⟨A, Z⟩
                have hAX : A = X := by simpa using hzx
                subst A
                have hZ : Z ∈ Y :: Ys := hperm.mem_iff.mp (by simp)
                have hrestp : (rest.map Prod.snd).Perm ((Y :: Ys).erase Z) := by
                  exact (hperm.trans (Decision.take_label hZ)).cons_inv
                have eZ : Shape w d (val ρ X) (val ρ Z) :=
                  hall (X,Z) (List.mem_cons_self)
                have hrestall : ∀ z ∈ rest,
                    Shape w d (val ρ z.1) (val ρ z.2) := by
                  intro z hz
                  exact hall z (List.mem_cons_of_mem _ hz)
                refine ⟨Z, hZ, eZ, ?_, q⟩
                · refine ⟨rest, hrestf, hrestp, ?_, hrestall⟩
                  simpa [List.reverse_cons, List.append_assoc] using hsep

end HP.Matching.Edge
