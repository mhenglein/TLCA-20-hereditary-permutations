import HP.Mixed

/-! A finite union of rectangles can be checked one coordinate at a time.

    `covers` is the one-child oracle.  For every split of the rows, either
    the selected tails cover all remaining tuples, or the first requirements
    in the other rows cover every possible first child. -/
namespace HP.Joint

variable {α β : Type}

def ExactCover (Sat : β → α → Prop) (covers : List α → Bool) : Prop :=
  ∀ as, covers as = true ↔ ∀ t, ∃ a ∈ as, Sat t a

def RowsLength (n : Nat) (rows : List (List α)) : Prop :=
  ∀ r, r ∈ rows → r.length = n

def heads : List (List α) → List α
  | [] => []
  | r::rs => match r with
    | [] => heads rs
    | a::_ => a :: heads rs

def tails : List (List α) → List (List α)
  | [] => []
  | r::rs => match r with
    | [] => tails rs
    | _::as => as :: tails rs

def splits : List γ → List (List γ × List γ)
  | [] => [([], [])]
  | x::xs =>
    (splits xs).flatMap fun p => [(x::p.1, p.2), (p.1, x::p.2)]

def rowActive (Sat : β → α → Prop) (t : β) : List α → Prop
  | [] => False
  | a::_ => Sat t a

def rowActiveDecidable (Sat : β → α → Prop) [DecidableRel Sat] (t : β)
    (r : List α) : Decidable (rowActive Sat t r) :=
  match r with
  | [] => isFalse (by intro h; exact h)
  | a::_ => by
      change Decidable (Sat t a)
      exact inferInstance

def satAny (Sat : β → α → Prop) [DecidableRel Sat] (t : β) : List α → Bool
  | [] => false
  | a::as => if Sat t a then true else satAny Sat t as

theorem satAny_iff (Sat : β → α → Prop) [DecidableRel Sat] (t : β) :
    ∀ as, satAny Sat t as = true ↔ ∃ a ∈ as, Sat t a := by
  intro as
  induction as with
  | nil => simp [satAny]
  | cons a as ih =>
    by_cases h : Sat t a <;> simp [satAny, h, ih]

def emptyRow : List α → Bool
  | [] => true
  | _::_ => false

def boxes (covers : List α → Bool) (rows : List (List α)) : Nat → Bool
  | 0 => rows.any emptyRow
  | n+1 =>
    (splits rows).all fun p =>
      if boxes covers (tails p.1) n then true else covers (heads p.2)

def RowCover (Sat : β → α → Prop) (n : Nat) (rows : List (List α)) : Prop :=
  ∀ ts, ts.length = n → ∃ r ∈ rows, PairwiseRel Sat ts r

theorem mem_heads_iff {rows : List (List α)} :
    a ∈ heads rows ↔ ∃ r ∈ rows, ∃ u, r = a::u := by
  induction rows with
  | nil => simp [heads]
  | cons r rs ih =>
    cases r with
    | nil => simpa [heads] using ih
    | cons b bs =>
      simp [heads, ih, eq_comm]

theorem mem_tails_iff {rows : List (List α)} :
    u ∈ tails rows ↔ ∃ r ∈ rows, ∃ a, r = a::u := by
  induction rows with
  | nil => simp [tails]
  | cons r rs ih =>
    cases r with
    | nil => simpa [tails] using ih
    | cons b bs =>
      simp [tails, ih, eq_comm]

theorem split_parts_mem {rows : List γ} {p : List γ × List γ}
    (h : p ∈ splits rows) :
    (∀ x ∈ p.1, x ∈ rows) ∧ (∀ x ∈ p.2, x ∈ rows) := by
  induction rows generalizing p with
  | nil =>
    simp [splits] at h
    subst p
    simp
  | cons x xs ih =>
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp h
    have qm := ih hq
    have hp' : p = (x::q.1, q.2) ∨ p = (q.1, x::q.2) := by
      simpa using hp
    rcases hp' with rfl | rfl
    · exact ⟨fun y hy => (List.mem_cons.mp hy).elim
          (fun e => e ▸ List.mem_cons_self)
          (fun e => List.mem_cons_of_mem _ (qm.1 _ e)),
        fun y hy => List.mem_cons_of_mem _ (qm.2 _ hy)⟩
    · exact ⟨fun y hy => List.mem_cons_of_mem _ (qm.1 _ hy),
        fun y hy => (List.mem_cons.mp hy).elim
          (fun e => e ▸ List.mem_cons_self)
          (fun e => List.mem_cons_of_mem _ (qm.2 _ e))⟩

theorem split_member {rows : List γ} {p : List γ × List γ}
    (h : p ∈ splits rows) (x : γ) (hx : x ∈ rows) :
    x ∈ p.1 ∨ x ∈ p.2 := by
  induction rows generalizing p x with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp h
    have qmem := ih hq
    have hp' : p = (y::q.1, q.2) ∨ p = (q.1, y::q.2) := by
      simpa using hp
    rcases hp' with rfl | rfl
    · rcases List.mem_cons.mp hx with rfl | hys
      · exact .inl List.mem_cons_self
      · rcases qmem _ hys with hleft | hright
        · exact .inl (List.mem_cons_of_mem _ hleft)
        · exact .inr hright
    · rcases List.mem_cons.mp hx with rfl | hys
      · exact .inr List.mem_cons_self
      · rcases qmem _ hys with hleft | hright
        · exact .inl hleft
        · exact .inr (List.mem_cons_of_mem _ hright)

theorem split_partition (P : γ → Prop) (decideP : DecidablePred P) (rows : List γ) :
    ∃ p, p ∈ splits rows ∧
      (∀ x ∈ p.1, P x) ∧ (∀ x ∈ p.2, ¬ P x) ∧
      (∀ x ∈ rows, P x → x ∈ p.1) ∧
      (∀ x ∈ rows, ¬ P x → x ∈ p.2) := by
  letI : DecidablePred P := decideP
  induction rows with
  | nil =>
    refine ⟨([], []), by simp [splits], ?_⟩
    simp
  | cons x xs ih =>
    obtain ⟨p, hp, hs, hr, hxs, hxr⟩ := ih
    by_cases hx : P x
    · have hmem : (x::p.1, p.2) ∈ splits (x::xs) := by
        rw [splits]
        exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      refine ⟨(x::p.1, p.2), hmem, ?_, hr, ?_, ?_⟩
      · intro y hy
        exact (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hs y)
      · intro y hy hpy
        exact (List.mem_cons.mp hy).elim (fun e => e ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (hxs y h hpy))
      · intro y hy hny
        exact (List.mem_cons.mp hy).elim (fun e => (hny (e ▸ hx)).elim)
          (fun h => hxr y h hny)
    · have hmem : (p.1, x::p.2) ∈ splits (x::xs) := by
        rw [splits]
        exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      refine ⟨(p.1, x::p.2), hmem, hs, ?_, ?_, ?_⟩
      · intro y hy
        exact (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hr y)
      · intro y hy hpy
        exact (List.mem_cons.mp hy).elim (fun e => (hx (e ▸ hpy)).elim)
          (fun h => hxs y h hpy)
      · intro y hy hny
        exact (List.mem_cons.mp hy).elim (fun e => e ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (hxr y h hny))

theorem tails_length {n : Nat} {rows : List (List α)}
    (h : RowsLength (n+1) rows) : RowsLength n (tails rows) := by
  intro u hu
  obtain ⟨r, hr, a, e⟩ := mem_tails_iff.mp hu
  subst r
  have q := h _ hr
  exact Nat.succ.inj q

theorem split_length_left {n : Nat} {rows : List (List α)}
    (h : RowsLength n rows) {p : List (List α) × List (List α)}
    (hp : p ∈ splits rows) : RowsLength n p.1 :=
  fun r hr => h r ((split_parts_mem hp).1 r hr)

theorem pairwise_cons_iff {t : β} {ts : List β} {a : α} {u : List α} :
    PairwiseRel Sat (t::ts) (a::u) ↔ Sat t a ∧ PairwiseRel Sat ts u := by
  constructor
  · intro h
    cases h with
    | cons h r => exact ⟨h, r⟩
  · rintro ⟨h, r⟩
    exact .cons h r

theorem row_cons {n : Nat} {r : List α} (h : r.length = n+1) :
    ∃ a u, r = a::u := by
  cases r with
  | nil => cases h
  | cons a u => exact ⟨a, u, rfl⟩

theorem pairwise_decompose {n : Nat} {t : β} {ts : List β}
    {r : List α} (hr : r.length = n+1)
    (h : PairwiseRel Sat (t::ts) r) :
    ∃ a u, r = a::u ∧ Sat t a ∧ PairwiseRel Sat ts u := by
  obtain ⟨a, u, e⟩ := row_cons hr
  subst r
  exact ⟨a, u, rfl, pairwise_cons_iff.mp h |>.1, pairwise_cons_iff.mp h |>.2⟩

/-- Only queries within one column need an exact answer. -/
def InColumns (Sat : β → α → Prop) (covers : List α → Bool) :
    Nat → List (List α) → Prop
  | 0, _ => True
  | n+1, rows => ∀ p ∈ splits rows,
      InColumns Sat covers n (tails p.1) ∧
      (covers (heads p.2) = true ↔ ∀ t, ∃ a ∈ heads p.2, Sat t a)

theorem boxes_local (Sat : β → α → Prop) (covers : List α → Bool)
    [DecidableRel Sat] :
    ∀ n rows, RowsLength n rows → InColumns Sat covers n rows →
      (boxes covers rows n = true ↔ RowCover Sat n rows) := by
  intro n
  induction n with
  | zero =>
    intro rows hlen _
    constructor
    · intro h ts hts
      change rows.any emptyRow = true at h
      have tsnil : ts = [] := List.eq_nil_of_length_eq_zero hts
      subst ts
      rw [List.any_eq_true] at h
      obtain ⟨r, hr, he⟩ := h
      refine ⟨r, hr, ?_⟩
      have er : r = [] := List.eq_nil_of_length_eq_zero (hlen r hr)
      subst r
      exact .nil
    · intro h
      change rows.any emptyRow = true
      rw [List.any_eq_true]
      obtain ⟨r, hr, hp⟩ := h [] rfl
      have er : r = [] := List.eq_nil_of_length_eq_zero (hlen r hr)
      subst r
      exact ⟨[], hr, rfl⟩
  | succ n ih =>
    intro rows hlen good
    constructor
    · intro h ts hts
      change (splits rows).all (fun p =>
        if boxes covers (tails p.1) n then true else covers (heads p.2)) = true at h
      cases ts with
      | nil => cases hts
      | cons t us =>
        have hus : us.length = n := Nat.succ.inj hts
        obtain ⟨p, hp, hs, hr, _, _⟩ := split_partition
          (fun r => rowActive Sat t r) (fun r => rowActiveDecidable Sat t r) rows
        have ha := (List.all_eq_true.mp h) p hp
        by_cases q : boxes covers (tails p.1) n = true
        · have qc := (ih (tails p.1) (tails_length (split_length_left hlen hp)) (good p hp).1).mp q
          obtain ⟨u, hu, huPair⟩ := qc us hus
          obtain ⟨r, hrp, a, e⟩ := mem_tails_iff.mp hu
          have act := hs r hrp
          subst r
          refine ⟨a::u, ?_, ?_⟩
          · exact split_parts_mem hp |>.1 _ hrp
          · exact pairwise_cons_iff.mpr ⟨act, huPair⟩
        · have hc : covers (heads p.2) = true := by
            simpa [q] using ha
          obtain ⟨a, haMem, hSat⟩ := (good p hp).2.mp hc t
          obtain ⟨r, hrp, u, e⟩ := mem_heads_iff.mp haMem
          exact (hr r hrp (by simpa [e, rowActive] using hSat)).elim
    · intro h
      change (splits rows).all (fun p =>
        if boxes covers (tails p.1) n then true else covers (heads p.2)) = true
      rw [List.all_eq_true]
      intro p hp
      by_cases q : boxes covers (tails p.1) n = true
      · simp [q]
      · have qnot : ¬ RowCover Sat n (tails p.1) := by
          intro g
          exact q ((ih (tails p.1) (tails_length (split_length_left hlen hp)) (good p hp).1).mpr g)
        simp only [if_neg q]
        apply (good p hp).2.mpr
        intro t
        by_cases right : satAny Sat t (heads p.2) = true
        · exact (satAny_iff Sat t _).mp right
        · have rightNo : ¬ ∃ a ∈ heads p.2, Sat t a := by
            intro e
            exact right ((satAny_iff Sat t _).mpr e)
          have left : RowCover Sat n (tails p.1) := by
            intro us hus
            obtain ⟨r, hr, hfull⟩ := h (t::us) (congrArg Nat.succ hus)
            rcases split_member hp r hr with inS | inR
            · obtain ⟨a, u, e, ha, hu⟩ := pairwise_decompose (hlen r hr) hfull
              exact ⟨u, mem_tails_iff.mpr ⟨r, inS, a, e⟩, hu⟩
            · obtain ⟨a, u, e, ha, hu⟩ := pairwise_decompose (hlen r hr) hfull
              exact (rightNo ⟨a, mem_heads_iff.mpr ⟨r, inR, u, e⟩, ha⟩).elim
          exact (qnot left).elim

theorem boxes_iff (Sat : β → α → Prop) (covers : List α → Bool)
    [DecidableRel Sat] (ok : ExactCover Sat covers) :
    ∀ n rows, RowsLength n rows →
      (boxes covers rows n = true ↔ RowCover Sat n rows) := by
  intro n rows l
  apply boxes_local Sat covers n rows l
  clear l
  induction n generalizing rows with
  | zero => trivial
  | succ _ ih => exact fun _ _ => ⟨ih _,ok _⟩

end HP.Joint
