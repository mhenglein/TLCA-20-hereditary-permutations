import HP.Families

/-! Finite representatives, common types and arity bounds. -/
namespace HP.Coverage
open Tm Ty Family

/-- Ty.p d is mathematical p_(d+1), hence its rank is d+2. -/
def rank : Ty → Nat
  | .top => 0
  | .q _ => 1
  | .p d => d+2
  | .meet a b => max (rank a) (rank b)
  | .arr a b => max (rank a + 1) (rank b)

theorem chain_rank {xs : List Ty} (h : ∀ X ∈ xs, rank X ≤ d) :
    rank (arrows xs (.q k)) ≤ d+1 := by
  induction xs with
  | nil => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons x xs ih =>
    rw [arrows_cons,rank]
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ (h _ (by simp)), ih (fun _ m => h _ (by simp [m]))⟩

theorem link_rank (r : Rel d X Y) : rank X ≤ d ∧ rank Y ≤ d := by
  induction r with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | next _ _ p ih =>
    constructor
    · apply chain_rank
      intro T h
      obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
      exact (ih z (p.mem_iff.mp m)).2
    · apply chain_rank
      intro T h
      obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
      exact (ih z m).1

def Slot (Γ : List Ty) (i d : Nat) := ∀ X, Γ[i]? = some X → rank X ≤ d
def Same (Γ : List Ty) (d : Nat) (t u : Tm) :=
  ∀ A, rank A ≤ d → (Has Γ t A ↔ Has Γ u A)

theorem Same.symm (g : Same Γ d t u) : Same Γ d u t :=
  fun X h => (g X h).symm

/-- Both spines have the same head and corresponding low-rank arguments. -/
inductive Aligned (Γ : List Ty) (d : Nat) : Tm → Tm → Prop
  | var : Slot Γ i (d+1) → Aligned Γ d (.var i) (.var i)
  | app : Aligned Γ d f g → Same Γ d x y → Aligned Γ d (.app f x) (.app g y)

theorem Aligned.symm (g : Aligned Γ d t u) : Aligned Γ d u t := by
  induction g with
  | var h => exact .var h
  | app _ h ih => exact .app ih h.symm

/-- Elimination only takes an argument type of strictly smaller rank. -/
theorem spine (h : Has Γ t A) (g : Aligned Γ d t u) : rank A ≤ d+1 ∧ Has Γ u A := by
  induction h generalizing u with
  | var h => cases g with | var s => exact ⟨s _ h,.var h⟩
  | lam | perm => cases g
  | top => exact ⟨Nat.zero_le _,.top⟩
  | intro _ _ ih jh =>
    obtain ⟨b,x⟩ := ih g
    obtain ⟨c,y⟩ := jh g
    exact ⟨Nat.max_le.mpr ⟨b,c⟩,.intro x y⟩
  | fst _ ih =>
    obtain ⟨b,x⟩ := ih g
    rw [rank] at b
    exact ⟨by omega,.fst x⟩
  | snd _ ih =>
    obtain ⟨b,x⟩ := ih g
    rw [rank] at b
    exact ⟨by omega,.snd x⟩
  | app _ a ih _ =>
    cases g with
    | app k e =>
      obtain ⟨b,x⟩ := ih k
      rw [rank] at b
      exact ⟨by omega,.app x ((e _ (by omega)).mp a)⟩

theorem under_lam (limit : r ≤ d+1)
    (h : ∀ X, rank X ≤ d → Same (X::Γ) r t u) :
    Same Γ r (lam t) (lam u) := by
  intro A g
  induction A with
  | top => exact iff_of_true .top .top
  | q => exact ⟨fun a => (has_lam_q a).elim, fun a => (has_lam_q a).elim⟩
  | meet X Y ih jh =>
    rw [rank] at g
    have a := ih (by omega)
    have b := jh (by omega)
    exact ⟨fun w => .intro (a.mp (.fst w)) (b.mp (.snd w)),
      fun w => .intro (a.mpr (.fst w)) (b.mpr (.snd w))⟩
  | arr X Y =>
    rw [rank] at g
    have a := h X (by omega) Y (by omega)
    exact ⟨fun w => .lam (a.mp (has_lam_arr w)),fun w => .lam (a.mpr (has_lam_arr w))⟩
  | p j =>
    rw [rank] at g
    have a {X Y} (p : Rel (j+1) X Y) : Has (X::Γ) t Y ↔ Has (X::Γ) u Y := by
      obtain ⟨b,c⟩ := link_rank p
      exact h X (by omega) Y (by omega)
    constructor
    · intro w
      obtain ⟨X,Y,p,v⟩ := has_lam_p w
      exact .perm p ((a p).mp v)
    · intro w
      obtain ⟨X,Y,p,v⟩ := has_lam_p w
      exact .perm p ((a p).mpr v)

theorem through_lams (m : Nat)
    (g : ∀ Δ : List Ty, Δ.length = m → (∀ X ∈ Δ, rank X ≤ d) → Aligned (Δ ++ Γ) d t u) :
    Same Γ (d+1) (lams m t) (lams m u) := by
  induction m generalizing Γ with
  | zero =>
    have a := g [] rfl (by simp)
    intro A _
    exact ⟨fun h => (spine h a).2, fun h => (spine h a.symm).2⟩
  | succ m ih =>
    apply under_lam (Nat.le_refl _)
    intro X hx
    apply ih
    intro Δ le b
    rw [← List.singleton_append, ← List.append_assoc]
    apply g _ (by simp [le])
    intro Y m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with m|rfl
    · exact b _ m
    · exact hx

/-- A finite replacement respecting every type of rank at most d.
    Only the expected slot in the ambient declaration is constrained. -/
def Cut (d i : Nat) (t : Tm) : Prop :=
  ∃ u, Height (d+1) i u ∧ (∀ k, i < k → Scoped k u) ∧
    ∀ Γ, Slot Γ i d → Same Γ d u t

theorem children (h : PairwiseRel (Cut d) xs ts) (labels : ∀ j ∈ xs, j < l) :
    ∃ us, PairwiseRel (Height (d+1)) xs us ∧
      (∀ k, l ≤ k → ∀ f, Scoped k f → Scoped k (apps f us)) ∧
      ∀ Γ, (∀ j, j < l → Slot Γ j d) → ∀ f g, Aligned Γ d f g →
        Aligned Γ d (apps f us) (apps g ts) := by
  induction h with
  | nil => exact ⟨[],.nil,fun _ _ _ a => a,fun _ _ _ _ a => a⟩
  | @cons i t xs ts a _ ih =>
    obtain ⟨u,e,s,p⟩ := a
    have b := labels i (by simp)
    obtain ⟨us,q,c,z⟩ := ih (fun j m => labels j (by simp [m]))
    exact ⟨u::us,.cons e q,
      fun k le f h => c k le (app f u) ⟨h,s _ (Nat.lt_of_lt_of_le b le)⟩,
      fun Γ r f g w => z Γ r _ _ (.app w (p Γ (r _ b)))⟩

theorem trivial_rank (h : rank A ≤ 0) : Has Γ t A := by
  induction A with
  | top => exact .top
  | meet X Y ih jh => rw [rank] at h; exact .intro (ih (by omega)) (jh (by omega))
  | _ => rw [rank] at h; exfalso; omega

theorem scoped_lams (g : Scoped (k+l) t) : Scoped k (lams l t) := by
  induction l generalizing k with
  | zero => exact g
  | succ l ih =>
    exact ih (k := k+1) (by rw [show k+1+l=k+(l+1) by omega]; exact g)

theorem finite_cut (h : PS d i t) : Cut d i t := by
  induction d generalizing i t with
  | zero =>
    exact ⟨var i,var_height i,fun _ b => b,
      fun _ _ _ r => iff_of_true (trivial_rank r) (trivial_rank r)⟩
  | succ d ih =>
    obtain ⟨l,ts,head,xs,p,g⟩ := h
    obtain ⟨us,q,s,b⟩ := children (l := l) (g.mono fun _ _ a => ih a)
      (fun _ m => List.mem_range.mp (p.mem_iff.mp m))
    refine ⟨lams l (apps (var (i+l)) us), ⟨l,us,heads _ _ _,xs,p,q⟩,?_,?_⟩
    · intro k hk
      exact scoped_lams (s (k+l) (by omega) _ (by rw [Scoped]; omega))
    · intro Γ slot
      have a : Same Γ (d+1) (lams l (apps (var (i+l)) us))
          (lams l (apps (var (i+l)) ts)) := by
        apply through_lams
        intro Δ len all
        apply b
        · intro j lt X e
          rw [List.getElem?_append_left (by omega)] at e
          exact all X (List.mem_of_getElem? e)
        · apply Aligned.var
          intro X e
          rw [List.getElem?_append_right (by omega),show i+l-Δ.length=i by omega] at e
          exact slot _ e
      exact fun A le => (a A le).trans head.steps.typed.symm

/-- One finite term simultaneously matches all types up to the stated rank. -/
theorem finite_representative (h : Test d t) :
    ∃ b, Closed (lam b) ∧ Height (d+1) 0 b ∧ Same [] d (lam b) t := by
  obtain ⟨b,w,v⟩ := h
  obtain ⟨a,k,c,p⟩ := finite_cut v
  refine ⟨a,c 1 (Nat.zero_lt_succ 0),k,?_⟩
  have q : Same [] d (lam a) (lam b) := by
    apply under_lam (d := d) (by omega)
    intro X r
    apply p
    intro Y e
    have : X = Y := by simpa using e
    exact this ▸ r
  exact fun A le => (q A le).trans (wh_iff w).symm

/-- Width is unrestricted. Only the height of the positive examples is bounded. -/
def CoversAt (d : Nat) (A : Ty) :=
  ∀ b, Closed (lam b) → Height (d+1) 0 b → Has [] (lam b) A

theorem forces (h : CoversAt (rank A) A) (g : Test (rank A) t) : Has [] t A := by
  obtain ⟨b,c,e,r⟩ := finite_representative g
  exact (r A (Nat.le_refl _)).mp (h _ c e)

theorem finite_bound (h : Common A) : CoversAt (rank A) A :=
  fun _ c f => h _ c ⟨_,_,WH.refl,f⟩

theorem common_forces (h : Common A) (g : Test (rank A) t) : Has [] t A :=
  forces (finite_bound h) g

theorem through_all (g : Hereditary t) (d : Nat) : Test d t :=
  (hereditary_iff.mp g d).reduceDepth (Nat.le_succ _)

theorem covers_iff : Common A ↔ CoversAt (rank A) A :=
  ⟨finite_bound,fun h _ _ f => forces h (through_all f.hereditary _)⟩

theorem common_iff : Common A ↔ ∀ t, Closed t → Hereditary t → Has [] t A :=
  ⟨fun h _ _ g => common_forces h (through_all g _),
   fun h _ c f => h _ c f.hereditary⟩

/-- The same family test can now use bounded-height positive examples only. -/
theorem exact_iff (S : Ty → Prop) :
    (∀ t, Closed t → (AcceptsAll S t ↔ Hereditary t)) ↔
    (∀ A, S A → CoversAt (rank A) A) ∧ Cofinal (Exposes S) := by
  rw [family_iff]
  apply and_congr_left
  intro _
  constructor
  · exact fun h _ a => finite_bound (fun t c f => h t c f.hereditary _ a)
  · exact fun h _ _ g A a => forces (h A a) (through_all g _)

/-- No set of target types, even an uncomputable one, picks out just FHP
    by requiring all its members in Tatsuta's system. -/
theorem no_family_for_fhp (S : Ty → Prop) :
    ¬ (∀ t, Closed t → (AcceptsAll S t ↔ FiniteHP t)) := by
  intro h
  apply infinite_not_finite
  apply (h _ infinite_hereditary.1).mp
  intro A a
  have g : Common A := fun t c f => (h _ c).mpr f A a
  exact common_iff.mp g _ infinite_hereditary.1 infinite_hereditary.2


/-- Exact closure under observations of bounded rank. The witness has
    to agree also on negative type judgments. -/
theorem approximation_iff :
    Hereditary t ↔ ∀ d, ∃ u, Closed u ∧ FiniteHP u ∧ Same [] d u t := by
  constructor
  · intro h d
    obtain ⟨a,c,f,q⟩ := finite_representative (through_all h d)
    exact ⟨_,c,⟨_,_,WH.refl,f⟩,q⟩
  · intro h
    apply characterization.mpr
    intro d
    obtain ⟨u,_,f,g⟩ := h (d+2)
    exact (g (.p d) (Nat.le_refl _)).mp (characterization.mp f.hereditary d)

/-- The smallest class defined by simultaneous positive typing requirements
    that contains all closed finite hereditary permutations is precisely HP
    on the closed domain. -/
theorem least_iff : Hereditary t ↔ ∀ A, Common A → Has [] t A := by
  constructor
  · exact fun g _ a => common_forces a (through_all g _)
  · intro h
    exact characterization.mpr (fun d =>
      h (.p d) (fun _ _ f => characterization.mp f.hereditary d))

/-- Each fixed common type is implied by a single computable marker.
    At rank zero use the first marker. -/
theorem one_marker :
    Common A ↔ ∀ t, Has [] t (.p (rank A - 1)) → Has [] t A := by
  constructor
  · exact fun h _ p => common_forces h ((depth_iff.mp p).reduceDepth (by omega))
  · exact fun h t _ f => h t (characterization.mp f.hereditary _)

/- Width cannot be bounded by the rank alone. -/
def slots : Nat → Ty
  | 0 => .q 0
  | k+1 => .arr .top (slots k)

def window (k : Nat) := Ty.arr (slots k) (slots k)

theorem window_rank (k : Nat) : rank (window k) = 2 := by
  have e : rank (slots k) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [slots,rank,ih]
  simp [window,rank,e]

theorem spend (ts : List Tm) (h : Has Γ f (slots (ts.length+r))) :
    Has Γ (apps f ts) (slots r) := by
  induction ts generalizing f with
  | nil => simpa [apps] using h
  | cons x ts ih =>
    rw [List.length_cons,Nat.succ_add,slots] at h
    exact ih (.app h .top)

theorem fit (m : Nat) (h : Γ[j]? = some (slots (ts.length+r))) :
    Has Γ (lams m (apps (var (j+m)) ts)) (slots (m+r)) := by
  induction m generalizing Γ j with
  | zero =>
    rw [Nat.zero_add]
    exact spend _ (.var h)
  | succ m ih =>
    rw [Nat.succ_add,slots,lams,show j+(m+1)=j+1+m by omega]
    exact .lam (ih (by simpa using h))

theorem room (h : Has Γ (lams m t) (slots k)) : m ≤ k := by
  induction m generalizing Γ k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases k with
    | zero => exact (has_lam_q h).elim
    | succ k => exact Nat.succ_le_succ (ih (has_lam_arr h))

/-- For any permutation-shaped root this fixed-rank type checks exactly
    that the root arity is at most k. Descendants are unrestricted. -/
theorem arity_iff (w : Head b m m ts) (count : ts.length = m) :
    Has [] (lam b) (window k) ↔ m ≤ k := by
  rw [w.steps.lam.typed]
  constructor
  · exact fun h => room (has_lam_arr h)
  · intro le
    have eq : k = m + (k-m) := by omega
    apply Has.lam
    have a := fit (Γ := [slots k]) (ts := ts) (r := k-m) (j := 0) m (by simp [count,le])
    rw [Nat.zero_add,← eq] at a
    exact a

theorem wide_iff (m k : Nat) : Has [] (lam (wide m)) (window k) ↔ m ≤ k :=
  arity_iff (heads m m ((List.range m).map Tm.var)) (by simp)

theorem next_width (k : Nat) :
    rank (window k) = 2 ∧
    (∀ m, m ≤ k → Has [] (lam (wide m)) (window k)) ∧
    Closed (lam (wide (k+1))) ∧ FiniteHP (lam (wide (k+1))) ∧
    ¬ Has [] (lam (wide (k+1))) (window k) := by
  obtain ⟨c,f⟩ := good 0 (k+1)
  exact ⟨window_rank _,fun _ le => (wide_iff _ _).mpr le,c,f,
    fun h => Nat.not_succ_le_self _ ((wide_iff _ _).mp h)⟩

end HP.Coverage
