import HP.FirstMarker

/-! A width and height bound from the maximum nesting of arrows.
    A single finite normal form works for the entire bounded fragment. -/
namespace HP.Decision
open Tm

def Matches (Γ : List Ty) (n : Nat) (t u : Tm) : Prop :=
  ∀ A, Allows true A → span A < n → (Has Γ t A ↔ Has Γ u A)

def Fits (Γ : List Ty) (i n : Nat) : Prop :=
  ∃ X, Γ[i]? = some X ∧ Allows false X ∧ span X < n

theorem Matches.symm (h : Matches Γ n t u) : Matches Γ n u t :=
  fun _ a b => (h _ a b).symm

inductive Along (Γ : List Ty) (n : Nat) : Tm → Tm → Prop
  | var : Fits Γ i (n+1) → Along Γ n (.var i) (.var i)
  | app : Along Γ n f g → Matches Γ n t u → Along Γ n (.app f t) (.app g u)

theorem Along.symm (h : Along Γ n t u) : Along Γ n u t := by
  induction h with
  | var a => exact .var a
  | app _ a ih => exact .app ih a.symm

theorem neutral (g : Along Γ n t u) (h : Has Γ t A) :
    Allows false A ∧ span A < n+1 ∧ Has Γ u A := by
  induction h generalizing u with
  | var e =>
    cases g with
    | var f =>
      obtain ⟨X,v,s,b⟩ := f
      cases Option.some.inj (v.symm.trans e)
      exact ⟨s,b,.var e⟩
  | top => exact ⟨rfl,Nat.zero_lt_succ _,.top⟩
  | lam | perm => cases g
  | intro _ _ ih jh =>
    obtain ⟨b,c,v⟩ := ih g
    obtain ⟨d,e,w⟩ := jh g
    rw [span]
    exact ⟨allow_meet.mpr ⟨b,d⟩,by omega,.intro v w⟩
  | fst _ ih =>
    obtain ⟨b,c,v⟩ := ih g
    rw [span] at c
    rw [allow_meet] at b
    exact ⟨b.1,by omega,.fst v⟩
  | snd _ ih =>
    obtain ⟨b,c,v⟩ := ih g
    rw [span] at c
    rw [allow_meet] at b
    exact ⟨b.2,by omega,.snd v⟩
  | app _ a ih _ =>
    cases g with
    | app k e =>
      obtain ⟨b,c,v⟩ := ih k
      rw [span] at c
      rw [allow_arr] at b
      exact ⟨b.2,by omega,.app v ((e _ b.1 (by omega)).mp a)⟩

theorem bind (g : ∀ X, Allows false X → span X < n → Matches (X::Γ) n t u)
    (p : Has Γ (lam t) (.p 0) ↔ Has Γ (lam u) (.p 0)) :
    Matches Γ (n+1) (lam t) (lam u) := by
  intro A s h
  induction A with
  | top => exact iff_of_true .top .top
  | p => cases allow_marker s; exact p
  | q => exact ⟨fun v => (has_lam_q v).elim, fun v => (has_lam_q v).elim⟩
  | meet X Y ih jh =>
    rw [span] at h
    rw [allow_meet] at s
    have a := ih s.1 (by omega)
    have b := jh s.2 (by omega)
    exact ⟨fun v => .intro (a.mp (.fst v)) (b.mp (.snd v)),
      fun v => .intro (a.mpr (.fst v)) (b.mpr (.snd v))⟩
  | arr X Y =>
    rw [span] at h
    rw [allow_arr] at s
    have a := g X s.1 (by omega) Y s.2 (by omega)
    exact ⟨fun v => .lam (a.mp (has_lam_arr v)),fun v => .lam (a.mpr (has_lam_arr v))⟩

def branch (i m : Nat) (ts : List Tm) := lams m (apps (var (i+m)) ts)
def cap (i n : Nat) := branch i n ((List.range n).map Tm.var)


theorem shiftFits (f : Fits Γ i n) (Y : Ty) : Fits (Y::Γ) (i+1) n := by
  obtain ⟨X,v,g⟩ := f
  exact ⟨X,by simpa using v,g⟩

theorem reject (v : Γ[i]? = some X) (s : span X < ts.length)
    (a : Has Γ (branch i (m+1) ts) (.p 0)) : False := by
  unfold branch at a
  rw [show i+(m+1)=i+1+m by omega] at a
  obtain ⟨Y,Z,r,h⟩ := has_lam_p a
  exact Nat.not_le_of_gt s (first_bound v r h)

/-- At the cutoff, both nodes expose more lambdas than any ordinary
    demand can inspect. The first marker would require too many inputs. -/
theorem overflow (a : d ≤ m) (b : d ≤ l) (v : Γ[i]? = some X)
    (s : span X < ts.length) (t : span X < us.length) :
    Matches Γ d (branch i m ts) (branch i l us) := by
  induction d generalizing m l Γ i with
  | zero => intro _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ d ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ a).elim
    | succ m =>
      cases l with
      | zero => exact (Nat.not_succ_le_zero _ b).elim
      | succ l =>
        apply bind
        · intro Y _ _
          rw [show i+(m+1)=i+1+m by omega,show i+(l+1)=i+1+l by omega]
          exact ih (by omega) (by omega) (i := i+1) (Γ := Y::Γ) (by simpa using v)
        · exact iff_of_false (reject v s) (reject v t)

theorem carry_first (v : Γ[i]? = some X) (b : span X ≤ n)
    (size : m+1 ≤ ts.length)
    (g : ∀ Y, Allows false Y → span Y < n →
      Matches (Y::Γ) n (branch (i+1) m ts) (branch (i+1) m us))
    (h : Has Γ (branch i (m+1) ts) (.p 0)) :
    Has Γ (branch i (m+1) us) (.p 0) := by
  unfold branch at h ⊢
  rw [show i+(m+1)=i+1+m by omega] at h ⊢
  obtain ⟨Y,Z,r,a⟩ := has_lam_p h
  obtain ⟨k,_,d,lt,rfl,rfl⟩ := first_choices v size r a
  have e : span (row k d) < n := by rw [row_span]; omega
  exact .perm r ((g _ (row_allowed _ _ _) e _ (row_allowed _ _ _) e).mp a)

theorem block (f : Fits Γ i (n+1)) (a : m ≤ ts.length) (b : m ≤ us.length)
    (h : ∀ Δ : List Ty, Δ.length = m →
      (∀ X ∈ Δ, Allows false X ∧ span X < n) →
      Along (Δ ++ Γ) n (apps (var (i+m)) ts) (apps (var (i+m)) us)) :
    Matches Γ (n+1) (branch i m ts) (branch i m us) := by
  induction m generalizing Γ i with
  | zero =>
    have z := h [] rfl (by simp)
    exact fun _ _ _ => ⟨fun v => (neutral z v).2.2,fun v => (neutral z.symm v).2.2⟩
  | succ m ih =>
    have g (X : Ty) (s : Allows false X) (r : span X < n) :
        Matches (X::Γ) n (branch (i+1) m ts) (branch (i+1) m us) := by
      have y := ih (shiftFits f X) (by omega) (by omega) (by
        intro Δ le ok
        rw [← List.singleton_append,← List.append_assoc,show i+1+m=i+(m+1) by omega]
        apply h _ (by simp [le])
        intro Y e
        simp only [List.mem_append,List.mem_singleton] at e
        rcases e with e | rfl
        · exact ok _ e
        · exact ⟨s,r⟩)
      exact fun _ w k => y _ w (by omega)
    apply bind
    · rw [show i+(m+1)=i+1+m by omega]
      exact g
    · obtain ⟨X,v,_,e⟩ := f
      exact ⟨carry_first v (by omega) a g,
        carry_first v (by omega) b (fun Y w k => (g Y w k).symm)⟩

/-- A compact tree at budget n has width at most n and height at most n+1.
    At maximum width only one shape is needed, with variable children. -/
def Compact : Nat → Nat → Tm → Prop
  | 0, i, u => u = var i
  | n+1, i, u => u = cap i (n+1) ∨
    ∃ m xs us, m ≤ n ∧ xs.Perm (List.range m) ∧
      PairwiseRel (Compact n) xs us ∧ u = branch i m us

def Proxy (n i : Nat) (t : Tm) :=
  ∃ u, Compact n i u ∧ ∀ Γ, Fits Γ i n → Matches Γ n u t

theorem descend (h : PairwiseRel (Proxy n) xs ts) (small : ∀ j ∈ xs, j < m) :
    ∃ us, PairwiseRel (Compact n) xs us ∧
      ∀ Γ, (∀ j, j < m → Fits Γ j n) → ∀ f g, Along Γ n f g →
        Along Γ n (apps f us) (apps g ts) := by
  induction h with
  | nil => exact ⟨[],.nil,fun _ _ _ _ a => a⟩
  | @cons i t xs ts a _ ih =>
    obtain ⟨u,c,p⟩ := a
    obtain ⟨us,q,b⟩ := ih (fun _ e => small _ (by simp [e]))
    exact ⟨u::us,.cons c q,fun Γ r _ _ w =>
      b Γ r _ _ (.app w (p Γ (r _ (small i (by simp)))))⟩

theorem compress (h : PS n i t) : Proxy n i t := by
  induction n generalizing i t with
  | zero => exact ⟨var i,rfl,fun _ _ _ _ b => (Nat.not_lt_zero _ b).elim⟩
  | succ n ih =>
    obtain ⟨m,ts,w,xs,p,s⟩ := h
    suffices Proxy (n+1) i (branch i m ts) by
      obtain ⟨u,c,b⟩ := this
      exact ⟨u,c,fun Γ f A r h => (b Γ f A r h).trans w.steps.typed.symm⟩
    by_cases e : m ≤ n
    · obtain ⟨us,q,g⟩ := descend (m := m) (s.mono fun _ _ a => ih a)
        (fun _ a => List.mem_range.mp (p.mem_iff.mp a))
      refine ⟨branch i m us, .inr ⟨m,xs,us,e,p,q,rfl⟩,?_⟩
      intro Γ f
      have lt := s.length_eq.symm.trans (p.length_eq.trans List.length_range)
      have lu := q.length_eq.symm.trans (p.length_eq.trans List.length_range)
      apply block f (by omega) (by omega)
      intro Δ len ok
      apply g
      · intro j lt
        have b : j < Δ.length := by omega
        refine ⟨Δ[j],?_,ok _ (List.getElem_mem b)⟩
        rw [List.getElem?_append_left b,List.getElem?_eq_getElem b]
      · apply Along.var
        obtain ⟨X,v,a⟩ := f
        refine ⟨X,?_,a⟩
        rw [List.getElem?_append_right (by omega),show i+m-Δ.length=i by omega]
        exact v
    · refine ⟨cap i (n+1), .inl rfl,?_⟩
      intro Γ f
      obtain ⟨X,v,_,b⟩ := f
      have lt := s.length_eq.symm.trans (p.length_eq.trans List.length_range)
      exact overflow (Nat.le_refl _) (by omega) v (by simpa using b) (by omega)

theorem children_valid
    (h : PairwiseRel (fun j u => Height (n+1) j u ∧ ∀ k, j < k → Scoped k u) xs us)
    (lt : ∀ j ∈ xs, j < k) :
    PairwiseRel (Height (n+1)) xs us ∧ ∀ t, Scoped k t → Scoped k (apps t us) := by
  induction h with
  | nil => exact ⟨.nil,fun _ a => a⟩
  | @cons i u xs ts w _ ih =>
    obtain ⟨p,q⟩ := ih (fun _ h => lt _ (by simp [h]))
    exact ⟨.cons w.1 p,fun t s => q (app t u) ⟨s,w.2 k (lt i (by simp))⟩⟩

theorem branch_valid (p : xs.Perm (List.range m))
    (h : PairwiseRel (fun j u => Height (n+1) j u ∧ ∀ k, j < k → Scoped k u) xs us) :
    Height (n+2) i (branch i m us) ∧ ∀ k, i < k → Scoped k (branch i m us) := by
  refine ⟨⟨m,us,Family.heads _ _ _,xs,p,h.mono fun _ _ v => v.1⟩,?_⟩
  intro k e
  apply Coverage.scoped_lams
  apply (children_valid h (k := k+m) ?_).2
  · rw [Scoped]; omega
  · intro j a
    have := List.mem_range.mp (p.mem_iff.mp a)
    omega

theorem vars_valid (xs : List Nat) :
    PairwiseRel (fun j u => Height (n+1) j u ∧ ∀ k, j < k → Scoped k u) xs (xs.map Tm.var) := by
  induction xs with
  | nil => exact .nil
  | cons j xs ih => exact .cons ⟨⟨0,[],.neu .refl,[],.nil,.nil⟩,fun _ a => a⟩ ih

theorem Compact.valid (c : Compact n i u) :
    Height (n+1) i u ∧ ∀ k, i < k → Scoped k u := by
  induction n generalizing i u with
  | zero =>
    change u = var i at c
    subst u
    exact ⟨var_height i,fun _ e => e⟩
  | succ n ih =>
    rw [Compact] at c
    rcases c with rfl|⟨m,xs,us,_,p,h,rfl⟩
    · exact branch_valid (.refl _) (vars_valid _)
    · exact branch_valid p (h.mono fun _ _ v => ih v)

theorem Compact.closed (c : Compact n 0 u) : Closed (lam u) :=
  c.valid.2 1 (by decide)

theorem Compact.finite (c : Compact n 0 u) : FiniteHP (lam u) :=
  ⟨_,n+1,.refl,c.valid.1⟩

/-- The same bounded normal form agrees on every allowed type through span n. -/
theorem bounded (h : Hereditary t) (n : Nat) :
    ∃ u, Compact n 0 u ∧ Matches [] (n+1) (lam u) t := by
  obtain ⟨b,w,g⟩ := Coverage.through_all h n
  obtain ⟨u,c,p⟩ := compress g
  refine ⟨u,c,?_⟩
  have a : Matches [] (n+1) (lam u) (lam b) := by
    apply bind
    · intro X s x
      exact p [X] ⟨X,rfl,s,x⟩
    · have hu : FiniteHP (lam u) := ⟨_,_,.refl,c.valid.1⟩
      exact iff_of_true (characterization.mp hu.hereditary 0)
        ((wh_iff w).mp (characterization.mp h 0))
  exact fun _ r k => (a _ r k).trans (wh_iff w).symm


theorem common_bounded (s : Allows true A) :
    Family.Common A ↔ ∀ u, Compact (span A) 0 u → Has [] (lam u) A := by
  constructor
  · exact fun h _ c => h _ c.closed c.finite
  · intro h t _ f
    obtain ⟨u,c,b⟩ := bounded f.hereditary (span A)
    exact (b A s (Nat.lt_succ_self _)).mp (h u c)

theorem markerFree_width (s : MarkerFree A) :
    (∀ t, Closed t → Hereditary t → Has [] t A) ↔
      ∀ u, Compact (span A) 0 u → Has [] (lam u) A :=
  Coverage.common_iff.symm.trans (common_bounded (s.safe true).allows)

end HP.Decision
