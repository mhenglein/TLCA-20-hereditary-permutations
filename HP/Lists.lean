import HP.Syntax

namespace HP

variable {α β γ δ : Type} {R : α → β → Prop} {xs : List α} {ys : List β}

theorem PairwiseRel.length_eq (h : PairwiseRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem PairwiseRel.mono {S : α → β → Prop} (h : PairwiseRel R xs ys)
    (f : ∀ a b, R a b → S a b) : PairwiseRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ _ r) ih

theorem PairwiseRel.zipWith {S : α → β → Prop} {T : α → β → Prop}
    (h : PairwiseRel R xs ys) (g : PairwiseRel S xs ys)
    (f : ∀ a b, R a b → S a b → T a b) : PairwiseRel T xs ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => cases g with | cons s gs => exact .cons (f _ _ r s) (ih gs)

theorem PairwiseRel.mapAlong {S : γ → β → Prop} {f : δ → α} {g : δ → γ}
    {zs : List δ} (h : PairwiseRel R (zs.map f) ys)
    (u : ∀ z ∈ zs, ∀ b, R (f z) b → S (g z) b) :
    PairwiseRel S (zs.map g) ys := by
  induction zs generalizing ys with
  | nil => cases h; exact .nil
  | cons z zs ih =>
    cases h with
    | cons r h' =>
      exact .cons (u z (by simp) _ r) (ih h' (fun w hw => u _ (by simp [hw])))

/-- Lift a permutation through a map, preserving multiplicities even when f is many-to-one. -/
theorem reorder {f : α → β} {zs : List β}
    (p : ys.Perm zs) (e : xs.map f = ys) :
    ∃ ws, xs.Perm ws ∧ ws.map f = zs := by
  induction p generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons => cases e
  | cons x _ ih =>
    cases xs with
    | nil => cases e
    | cons a as =>
      obtain ⟨rfl, et⟩ := List.cons.inj e
      obtain ⟨ws, pw, ew⟩ := ih et
      exact ⟨a::ws, .cons a pw, congrArg (List.cons _) ew⟩
  | swap x y l =>
    rcases xs with _|⟨a,_|⟨b,bs⟩⟩ <;> simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨b::a::bs, .swap b a bs, rfl⟩
  | trans _ _ ih jh =>
    obtain ⟨u, p, eu⟩ := ih e
    obtain ⟨v, q, ev⟩ := jh eu
    exact ⟨v, p.trans q, ev⟩

theorem lookup_range {ps : List (Nat × α)} {n : Nat} {z : Nat × α}
    (e : ps.map Prod.fst = List.range n) (hz : z ∈ ps) :
    (ps.map Prod.snd)[z.1]? = some z.2 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
  have lt : i < n := by
    have l := congrArg List.length e
    rw [List.length_map, List.length_range] at l
    rw [← l]
    obtain ⟨j,_⟩ := List.getElem?_eq_some_iff.mp hi
    exact j
  have eq := List.getElem?_range lt
  rw [← e, List.getElem?_map, hi] at eq
  have iz : z.1 = i := Option.some.inj eq
  rw [List.getElem?_map, iz, hi]; rfl

theorem label_perm {as bs : List α} (p : as.Perm bs) :
    ∃ zs : List (Nat × α), zs.map Prod.snd = as ∧
      (zs.map Prod.fst).Perm (List.range bs.length) ∧
      ∀ z ∈ zs, bs.reverse[z.1]? = some z.2 := by
  let orig := (List.range bs.length).zip bs.reverse
  have a : orig.map Prod.fst = List.range bs.length := List.map_fst_zip (by simp)
  have b : orig.map Prod.snd = bs.reverse := List.map_snd_zip (by simp)
  obtain ⟨zs, h, e⟩ := reorder ((List.reverse_perm bs).trans p.symm) b
  refine ⟨zs, e, a ▸ h.symm.map Prod.fst, ?_⟩
  intro z hz
  rw [← b]
  exact lookup_range a (h.mem_iff.mpr hz)

end HP
