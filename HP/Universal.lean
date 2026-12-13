import HP.Compress
import HP.Reduction

/-! The root has both sides bounded. It needs no extra slot.
    All requests use the very same representative. -/
namespace HP.Deep
open Tm Decision Fixed Joint

theorem root (g : PS n i t) :
    ∃ u, Basis n 0 i u ∧ ∀ X Y, span X < n → span Y < n →
      ∀ Γ : List Ty, Γ[i]? = some X → Has Γ u Y → Has Γ t Y := by
  cases n with
  | zero => exact ⟨var i,rfl,fun _ _ b => (Nat.not_lt_zero _ b).elim⟩
  | succ n =>
    obtain ⟨m,ts,w,js,p,c⟩ := g
    by_cases e : n+1 ≤ m
    · refine ⟨cap i (n+1),.inl rfl,?_⟩
      intro X Y x y Γ v h
      exact w.steps.typed.mpr (wide_small (n := n+1) (k := n+1) (X' := X)
        (g := .cut 0) (us := (List.range (n+1)).map var) (by omega)
        v ⟨x,rfl⟩ (.inl ⟨y,rfl⟩) (by simp) (Nat.le_refl _) e h)
    · obtain ⟨us,s,f,h⟩ := chooseChildren (c.mono (fun _ _ u => compress u))
        (p.nodup_iff.mpr (distinct_range _))
      refine ⟨_,.inr ⟨m,js,us,by omega,p,f,rfl⟩,?_⟩
      intro X Y x y Γ v z
      exact w.steps.typed.mpr (retain p (f.mono fun _ _ a => a.bound) c.length_eq h
        false Γ Γ X X Y Y v v (.inl ⟨x,rfl⟩) (.inl ⟨y,rfl⟩) z)

theorem together (xs : List Request) (g : Tree 0 u) :
    ∃ t, Basis (budget xs) 0 0 t ∧ ∀ a ∈ xs, accepts t a → accepts u a := by
  obtain ⟨t,c,r⟩ := root ((tree_iff.mp g (budget xs)).reduceDepth (Nat.le_succ _))
  refine ⟨t,c,?_⟩
  intro a e
  have b := enough e
  unfold allowance at b
  exact r a.1 a.2 (by omega) (by omega) [a.1] rfl

/-- The first sample is the cap. Its long block of lambdas permits a
    structural test, even if finding all possible marker witnesses would
    make the general normal-form checker expensive. -/
theorem cap_iff (x : span X < n) (y : span Y < n) :
    acceptsEndless Y = true ↔ Has [X] (cap 0 n) Y := by
  constructor
  · exact fun h => Uniform.long_enough (m := n) h (Nat.le_of_lt y)
  · exact fun h => Uniform.wide_end (i := 0) (X := X) (ts := (List.range n).map var)
      (m := n) (Γ := [X]) rfl (by simpa using x) h y

def capAnswers (xs : List Request) := xs.any fun a => acceptsEndless a.2

theorem capAnswers_iff : capAnswers xs = true ↔
    ∃ a ∈ xs, accepts (cap 0 (budget xs)) a := by
  rw [capAnswers,List.any_eq_true]
  apply exists_congr
  intro a
  apply and_congr_right
  intro h
  have b := enough h
  unfold allowance at b
  exact cap_iff (by omega) (by omega)

def checkList (xs : List Request) (u : Tm) : Bool :=
  if u = cap 0 (budget xs) then capAnswers xs else succeeds u xs

theorem checkList_iff (g : Normal u) :
    checkList xs u = true ↔ ∃ a ∈ xs, accepts u a := by
  unfold checkList
  split
  · subst u; exact capAnswers_iff
  · exact succeeds_iff g

def miss (xs : List Request) : Option Tm :=
  scan (budget xs) 0 0 fun u => if checkList xs u then none else some u

theorem miss_iff : miss xs = none ↔ Covers xs := by
  rw [miss,(scan_ok _ _ _).pass]
  constructor
  · intro h u g
    obtain ⟨t,c,p⟩ := together xs g
    have k : checkList xs t = true := by simpa using h t c
    obtain ⟨a,e,r⟩ := (checkList_iff c.bound.normal).mp k
    exact ⟨a,e,p a e r⟩
  · intro h t c
    rw [if_pos ((checkList_iff c.bound.normal).mpr (h t (normal_tree c.bound)))]

theorem miss_some (h : miss xs = some u) :
    TreeAt (budget xs) (budget xs) 0 u ∧ ∀ a ∈ xs, ¬ accepts u a := by
  obtain ⟨t,c,e⟩ := (scan_ok _ _ _).hit _ _ h
  split at e
  · cases e
  · rename_i f
    cases e
    exact ⟨c.bound,fun a k y => f ((checkList_iff c.bound.normal).mpr ⟨a,k,y⟩)⟩

def covers (xs : List Request) := (miss xs).isNone

theorem covers_iff : covers xs = true ↔ Covers xs :=
  Option.isNone_iff_eq_none.trans miss_iff

def decideAlternatives (xs : List Request) : Decidable (Covers xs) :=
  decidable_of_iff (covers xs = true) covers_iff

theorem one_child : covers (goals X ys) = true ↔
    ∀ u, Tree 0 u → ∃ Y ∈ ys, Has [X] u Y :=
  covers_iff.trans goals_iff

/-- The earlier decomposition can now be used without any guard. -/
def viaChildren (A : Ty) := reduce (fun D ys => covers (goals D ys)) A

theorem viaChildren_iff : viaChildren A = true ↔
    ∀ t, Closed t → Hereditary t → Has [] t A :=
  unrestricted _ (fun _ _ => covers_iff)

/-- A finite prefix suffices for the arrow judgments. Supply the
    exposed marker judgments separately on the original input. -/
theorem prefix_repr (g : Test n t) :
    ∃ u, Basis n 0 0 u ∧ ∀ A, span A ≤ n →
      (∀ d path, Proj path A (.p d) → Has [] t (.p d)) → Has [] (lam u) A → Has [] t A := by
  obtain ⟨b,w,p⟩ := g
  obtain ⟨u,c,q⟩ := root p
  refine ⟨u,c,?_⟩
  intro A s exposed h
  induction A with
  | top => exact .top
  | q => exact (has_lam_q h).elim
  | p d => exact exposed d [] .nil
  | meet X Y ih jh =>
    rw [span] at s
    exact .intro (ih (by omega) (fun d _ a => exposed d _ (.fst a)) (.fst h))
      (jh (by omega) (fun d _ a => exposed d _ (.snd a)) (.snd h))
  | arr X Y =>
    rw [span] at s
    exact (wh_iff w).mpr (.lam (q X Y (by omega) (by omega) [X] rfl (has_lam_arr h)))

theorem representative (g : Hereditary t) (n : Nat) :
    ∃ u, Basis n 0 0 u ∧ ∀ A, span A ≤ n → Has [] (lam u) A → Has [] t A := by
  obtain ⟨u,c,q⟩ := prefix_repr (Coverage.through_all g n)
  exact ⟨u,c,fun A b => q A b (fun d _ _ => characterization.mp g d)⟩

def capTest : Ty → Bool
  | .top | .p _ => true
  | .q _ => false
  | .meet X Y => capTest X && capTest Y
  | .arr _ Y => acceptsEndless Y

theorem capTest_iff (g : TreeAt w d 0 (cap 0 n)) (b : span A ≤ n) :
    capTest A = true ↔ Has [] (lam (cap 0 n)) A := by
  induction A with
  | top => exact iff_of_true rfl .top
  | q => exact iff_of_false (by simp [capTest]) has_lam_q
  | p j => exact iff_of_true rfl (characterization.mp g.finite.hereditary j)
  | meet X Y ih jh =>
    rw [span] at b
    rw [capTest,Bool.and_eq_true,ih (by omega),jh (by omega)]
    exact ⟨fun h => .intro h.1 h.2,fun h => ⟨.fst h,.snd h⟩⟩
  | arr X Y =>
    rw [span] at b
    exact (cap_iff (X := X) (Y := Y) (n := n) (by omega) (by omega)).trans
      ⟨fun h => .lam h,has_lam_arr⟩

def checkRoot (A : Ty) (u : Tm) : Bool :=
  if u = cap 0 (span A) then capTest A else test (lam u) A

theorem checkRoot_iff (g : TreeAt w d 0 u) :
    checkRoot A u = true ↔ Has [] (lam u) A := by
  unfold checkRoot
  split
  · subst u; exact capTest_iff g (Nat.le_refl _)
  · exact test_iff g.normal

def counterexample (A : Ty) : Option Tm :=
  scan (span A) 0 0 fun u => if checkRoot A u then none else some (lam u)

theorem counterexample_iff : counterexample A = none ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := by
  rw [counterexample,(scan_ok _ _ _).pass]
  constructor
  · intro f t _ g
    obtain ⟨u,c,p⟩ := representative g (span A)
    apply p A (Nat.le_refl _)
    exact (checkRoot_iff c.bound).mp (by simpa using f u c)
  · intro f u c
    rw [if_pos ((checkRoot_iff c.bound).mpr
      (f _ c.bound.closed c.bound.finite.hereditary))]

theorem counterexample_some (h : counterexample A = some t) :
    Counter A t ∧ Normal t ∧ ∃ u, t = lam u ∧ TreeAt (span A) (span A) 0 u := by
  obtain ⟨u,c,e⟩ := (scan_ok _ _ _).hit _ _ h
  split at e
  · cases e
  · rename_i f
    cases e
    have a := c.bound
    exact ⟨⟨a.closed,a.finite,fun g => f ((checkRoot_iff a).mpr g)⟩,
      a.normal,u,rfl,a⟩

theorem width_iff : (∀ t, Closed t → Hereditary t → Has [] t A) ↔
    ∀ u, TreeAt (span A) (span A) 0 u → Has [] (lam u) A := by
  constructor
  · exact fun h _ v => h _ v.closed v.finite.hereditary
  intro h
  apply counterexample_iff.mp
  cases e : counterexample A with
  | none => rfl
  | some t =>
    obtain ⟨⟨_,_,f⟩,_,u,rfl,g⟩ := counterexample_some e
    exact (f (h u g)).elim

def decideCoverage (A : Ty) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  decidable_of_iff (counterexample A = none) counterexample_iff

end HP.Deep
