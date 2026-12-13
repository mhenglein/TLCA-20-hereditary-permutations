import HP.Types

/-! A small constructive solver for finite equality and disequality stores.

    Indices below `b` are fixed to their own names.  An equation can therefore
    eliminate an unfixed index by replacing it everywhere with its partner.
    Once all equations have been eliminated, the identity environment satisfies
    exactly the stores whose remaining disequalities have distinct endpoints.
 -/
namespace HP.Constraint

abbrev Env := Nat → Nat

def Fixes (b : Nat) (ρ : Env) : Prop := ∀ i, i < b → ρ i = i

structure Store where
  eqs : List (Nat × Nat) := []
  neqs : List (Nat × Nat) := []

def EqOK (es : List (Nat × Nat)) (ρ : Env) : Prop :=
  ∀ a ∈ es, ρ a.1 = ρ a.2

def NeOK (ns : List (Nat × Nat)) (ρ : Env) : Prop :=
  ∀ a ∈ ns, ρ a.1 ≠ ρ a.2

def Store.Ok (s : Store) (ρ : Env) : Prop :=
  EqOK s.eqs ρ ∧ NeOK s.neqs ρ

def replace (x y i : Nat) : Nat := if i = x then y else i

def replacePair (x y : Nat) (p : Nat × Nat) : Nat × Nat :=
  (replace x y p.1, replace x y p.2)

def changeEnv (x y : Nat) (ρ : Env) : Env :=
  fun i => if i = x then ρ y else ρ i

def choose (b a c : Nat) : Nat × Nat :=
  if a < b then (a,c) else if c < b then (c,a)
  else if a ≤ c then (a,c) else (c,a)

def solveFuel (b fuel : Nat) : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], ns => ns.all fun p => p.1 != p.2
  | (a,c)::es, ns =>
      match fuel with
      | 0 => false
      | fuel+1 =>
        if a == c then solveFuel b fuel es ns
        else if a < b && c < b then false
        else
          let p := choose b a c
          solveFuel b fuel (es.map (replacePair p.2 p.1))
            (ns.map (replacePair p.2 p.1))

def solve (b : Nat) (es ns : List (Nat × Nat)) : Bool :=
  solveFuel b es.length es ns

def Store.possible (s : Store) (b : Nat) : Bool := solve b s.eqs s.neqs

private theorem replace_eval (ρ : Env) (x y i : Nat) :
    ρ (replace x y i) = changeEnv x y ρ i := by
  unfold replace changeEnv
  split <;> rfl

private theorem replace_eqOK (ρ : Env) (x y : Nat) (es : List (Nat × Nat)) :
    EqOK (es.map (replacePair x y)) ρ ↔ EqOK es (changeEnv x y ρ) := by
  constructor
  · intro h p hp
    have e := h (replacePair x y p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [replacePair, replace_eval] using e
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have e := h q hq
    simpa [replacePair, replace_eval] using e

private theorem replace_neOK (ρ : Env) (x y : Nat) (ns : List (Nat × Nat)) :
    NeOK (ns.map (replacePair x y)) ρ ↔ NeOK ns (changeEnv x y ρ) := by
  constructor
  · intro h p hp e
    apply h (replacePair x y p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [replacePair, replace_eval] using e
  · intro h p hp e
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    apply h q hq
    simpa [replacePair, replace_eval] using e

private theorem fixes_change (h : x ≥ b) :
    Fixes b ρ ↔ Fixes b (changeEnv x y ρ) := by
  constructor
  · intro f i hi
    by_cases e : i = x
    · exact (Nat.not_lt_of_ge h (e ▸ hi)).elim
    · simpa [changeEnv,e] using f i hi
  · intro f i hi
    by_cases e : i = x
    · exact (Nat.not_lt_of_ge h (e ▸ hi)).elim
    · have q := f i hi
      simpa [changeEnv,e] using q

private theorem changeEnv_eq (h : ρ x = ρ y) : changeEnv x y ρ = ρ := by
  funext i
  by_cases e : i = x
  · simp [changeEnv,e,h]
  · simp [changeEnv,e]

private theorem choose_props (hneq : a ≠ c)
    (hnot : ¬ (a < b ∧ c < b)) :
    (choose b a c).1 ≠ (choose b a c).2 ∧
    (choose b a c).2 ≥ b ∧
    (((choose b a c).1 = a ∧ (choose b a c).2 = c) ∨
      ((choose b a c).1 = c ∧ (choose b a c).2 = a)) := by
  unfold choose
  by_cases ha : a < b
  · have hc : b ≤ c := by
      by_cases hc : b ≤ c
      · exact hc
      · exact False.elim (hnot ⟨ha, Nat.lt_of_not_ge hc⟩)
    simp [ha, hc, hneq]
  by_cases hc : c < b
  · have hb : b ≤ a := Nat.le_of_not_gt ha
    have hca : c ≠ a := fun e => hneq e.symm
    simp [ha, hc, hneq, hca, hb]
  by_cases hac : a ≤ c
  · have hb : b ≤ c := Nat.le_of_not_gt hc
    simp [ha, hc, hac, hneq, hb]
  · have hb : b ≤ a := Nat.le_of_not_gt ha
    have hca' : c ≠ a := fun e => hneq e.symm
    simp [ha, hc, hac, hneq, hca', hb]

private theorem eliminate_iff {b a c : Nat} {q : Nat × Nat}
    {es ns : List (Nat × Nat)} (hlose : q.2 ≥ b)
    (hpair : (q.1 = a ∧ q.2 = c) ∨ (q.1 = c ∧ q.2 = a)) :
    (∃ ρ, Fixes b ρ ∧ EqOK ((a,c)::es) ρ ∧ NeOK ns ρ) ↔
      ∃ ρ, Fixes b ρ ∧
        EqOK (es.map (replacePair q.2 q.1)) ρ ∧
        NeOK (ns.map (replacePair q.2 q.1)) ρ := by
  constructor
  · rintro ⟨ρ,hfix,he,hn⟩
    have head := he (a,c) (by simp)
    have same : ρ q.2 = ρ q.1 := by
      rcases hpair with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact head.symm
      · exact head
    have ce : changeEnv q.2 q.1 ρ = ρ := changeEnv_eq same
    refine ⟨ρ,hfix,?_,?_⟩
    · apply (replace_eqOK ρ q.2 q.1 es).2
      have hetail : EqOK es ρ := fun z hz => he z (List.mem_cons_of_mem _ hz)
      simpa [ce] using hetail
    · apply (replace_neOK ρ q.2 q.1 ns).2
      simpa [ce] using hn
  · rintro ⟨ρ,hfix,he,hn⟩
    have hfix' : Fixes b (changeEnv q.2 q.1 ρ) := (fixes_change hlose).mp hfix
    refine ⟨changeEnv q.2 q.1 ρ,hfix',?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rcases hpair with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [changeEnv]
      · exact (replace_eqOK ρ q.2 q.1 es).mp he z hz
    · exact (replace_neOK ρ q.2 q.1 ns).mp hn

private theorem nil_iff (fuel : Nat) :
    solveFuel b fuel [] ns = true ↔ ∃ ρ, Fixes b ρ ∧ EqOK [] ρ ∧ NeOK ns ρ := by
  simp only [solveFuel]
  constructor
  · intro h
    refine ⟨id, ?_, ?_, ?_⟩
    · intro i hi; rfl
    · intro a ha; cases ha
    · intro a ha
      have q := (List.all_eq_true.mp h) a ha
      simpa [beq_iff_eq] using q
  · rintro ⟨ρ,_,_,h⟩
    apply List.all_eq_true.mpr
    intro a ha
    have hn : a.1 ≠ a.2 := by
      intro e
      exact (h a ha) (by simp [e])
    simpa [beq_iff_eq] using hn

private theorem solveFuel_iff : ∀ n (es ns : List (Nat × Nat)), es.length ≤ n →
    (solveFuel b n es ns = true ↔ ∃ ρ, Fixes b ρ ∧ EqOK es ρ ∧ NeOK ns ρ) := by
  intro n es ns
  induction n generalizing es ns with
  | zero =>
    intro h
    have : es = [] := by
      cases es with
      | nil => rfl
      | cons p es => exact (Nat.not_succ_le_zero _ h).elim
    subst es
    exact nil_iff _
  | succ n ih =>
    intro hlen
    cases es with
    | nil => exact nil_iff _
    | cons p es =>
      rcases p with ⟨a,c⟩
      have htail : es.length ≤ n := by
        exact Nat.le_of_succ_le_succ hlen
      by_cases hac : a = c
      · subst c
        have hs : solveFuel b (n+1) ((a,a)::es) ns = solveFuel b n es ns := by rw [solveFuel,if_pos (beq_iff_eq.mpr rfl)]
        rw [hs, ih es ns htail]
        constructor
        · rintro ⟨ρ,hf,he,hn⟩
          exact ⟨ρ,hf,fun z hz => by
            rcases List.mem_cons.mp hz with rfl|hz
            · rfl
            · exact he z hz,hn⟩
        · rintro ⟨ρ,hf,he,hn⟩
          have et : EqOK es ρ := fun z hz => he z (List.mem_cons_of_mem _ hz)
          exact ⟨ρ,hf,et,hn⟩
      · by_cases hfixed : a < b ∧ c < b
        · have hs : solveFuel b (n+1) ((a,c)::es) ns = false := by
            rw [solveFuel,if_neg (mt beq_iff_eq.mp hac),if_pos]
            exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hfixed.1,decide_eq_true hfixed.2⟩
          rw [hs]
          constructor
          · intro h; cases h
          · rintro ⟨ρ,hf,he,hn⟩
            have ea := he (a,c) (by simp)
            have aa := hf a hfixed.1
            have cc := hf c hfixed.2
            exact (hac (by simpa [aa,cc] using ea)).elim
        · let q : Nat × Nat := choose b a c
          have qp := choose_props (b := b) hac hfixed
          have hlose : q.2 ≥ b := qp.2.1
          have hqac : (q.1 = a ∧ q.2 = c) ∨ (q.1 = c ∧ q.2 = a) := qp.2.2
          have hs : solveFuel b (n+1) ((a,c)::es) ns =
              solveFuel b n (es.map (replacePair q.2 q.1))
                (ns.map (replacePair q.2 q.1)) := by
            rw [solveFuel,if_neg (mt beq_iff_eq.mp hac),if_neg]
            intro e
            obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp e
            exact hfixed ⟨of_decide_eq_true x,of_decide_eq_true y⟩
          have hmap : (es.map (replacePair q.2 q.1)).length ≤ n := by
            simp only [List.length_map]
            exact htail
          rw [hs, ih _ _ hmap]
          exact (eliminate_iff hlose hqac).symm

private theorem solve_iff :
    solve b es ns = true ↔ ∃ ρ, Fixes b ρ ∧ EqOK es ρ ∧ NeOK ns ρ :=
  by
    exact solveFuel_iff (b := b) es.length es ns (Nat.le_refl _)

theorem Store.possible_iff {s : Store} {b : Nat} :
    s.possible b = true ↔ ∃ ρ, Fixes b ρ ∧ s.Ok ρ := by
  unfold Store.possible Store.Ok
  exact solve_iff

end HP.Constraint
