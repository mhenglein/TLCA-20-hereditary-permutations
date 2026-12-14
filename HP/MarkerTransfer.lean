import HP.MarkerCut

/-! Change marker indices on a permutation tree. Following an arrow
domain spends one unit of the budget. A marker introduction allocates
its first binder at the current budget. -/
namespace HP.Marker
open Ty Tm Decision Fixed

/-- Inspect all domains offered on the result spine, including every
choice of intersection projections along the spine. -/
def Path (P : Ty → Prop) : Ty → Prop
  | .arr X Y => P X ∧ Path P Y
  | .meet X Y => Path P X ∧ Path P Y
  | _ => True

theorem Path.part (a : Path P X) (e : Y ∈ parts X) : Path P Y := by
  induction X with
  | top => cases e
  | meet _ _ x y => exact (List.mem_append.mp e).elim (x a.1) (y a.2)
  | _ => cases List.mem_singleton.mp e; exact a

theorem path_chain (a : ∀ X ∈ xs, P X) (k : Nat) : Path P (arrows xs (.q k)) := by
  induction xs with
  | nil => trivial
  | cons _ _ ih =>
    exact ⟨a _ List.mem_cons_self,ih fun _ e => a _ (List.mem_cons_of_mem _ e)⟩

theorem path_small (b : span A ≤ k) (h : ∀ X, span X < k → P X) : Path P A := by
  induction A with
  | arr X Y _ y =>
    rw [span] at b
    exact ⟨h X (by omega),y (by omega)⟩
  | meet X Y x y =>
    rw [span] at b
    exact ⟨x (by omega),y (by omega)⟩
  | _ => trivial

def Decl (k : Nat) (X : Ty) := span X ≤ k ∨ ∃ d Y, Rel d X Y
def Demand (k : Nat) := Path (Decl (k-1))

theorem small_demand (b : span A ≤ k) : Demand k A :=
  path_small b fun _ u => .inl (by omega)

theorem link_demand (r : Rel d X Y) (k : Nat) : Demand k Y := by
  cases r with
  | zero => trivial
  | next g =>
    apply path_chain
    intro A e
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp e
    exact .inr ⟨_,_,g x h⟩

/-- If the old declaration is small, every argument type from it is
small enough to use either budget at the newly bound variable. -/
def Argument (k : Nat) (X D : Ty) :=
  Demand k D ∧ (span X ≤ k+1 → span D ≤ k)

theorem Decl.path (x : Decl (k+1) X) : Path (Argument k X) X := by
  by_cases b : span X ≤ k+1
  · exact path_small b fun _ u => ⟨small_demand (by omega),fun _ => by omega⟩
  obtain ⟨d,Y,r⟩ := x.resolve_left b
  cases r with
  | zero => trivial
  | next g _ p =>
    apply path_chain
    intro A e
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp e
    exact ⟨link_demand (g x (p.mem_iff.mp h)) _,fun z => (b z).elim⟩

/-- Move all usable components of a neutral term. -/
def Carry (f : Nat → Nat) (k : Nat) (X : Ty) (Γ Δ : List Ty) (t : Tm) :=
  ∀ A, Has Γ t A → ∀ B ∈ parts A,
    Path (Argument k X) B ∧ Has Δ t (change f (k+1) B)

theorem start (v : Γ[i]? = some X) (w : Δ[i]? = some (change f (k+1) X))
    (x : Decl (k+1) X) : Carry f k X Γ Δ (var i) := by
  intro A h B m
  rcases origins h m with ⟨_,T,z,l,p⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
  cases Option.some.inj (v.symm.trans l)
  exact ⟨x.path.part p,change_parts.mp (.var w) B p⟩

theorem Carry.app (c : Carry f k X Γ Δ t)
    (a : ∀ D, Argument k X D → Has Γ u D → Has Δ u (change f k D)) :
    Carry f k X Γ Δ (app t u) := by
  intro A h B m
  rcases origins h m with ⟨_,_,z,_⟩|⟨_,_,D,E,z,v,w,p⟩|⟨_,z⟩ <;> cases z
  obtain ⟨path,typed⟩ := c _ v _ List.mem_cons_self
  rw [change_arr] at typed
  exact ⟨path.2.part p,change_parts.mp (.app typed (a D path.1 w)) _ p⟩

def Moves (f : Nat → Nat) (n i : Nat) (t : Tm) :=
  ∀ k, n ≤ k → Above k f → ∀ Γ Δ : List Ty, ∀ X Y,
    Γ[i]? = some X → Δ[i]? = some (change f k X) →
    Decl k X → Demand k Y → Has Γ t Y → Has Δ t (change f k Y)

/-- A child can see one binder. Only the binder introduced by a marker
may have the extra unit, and then the old head was small. -/
def Slots (f : Nat → Nat) (k : Nat) (X : Ty) (js : List Nat) (m : Nat)
    (Γ Δ : List Ty) := ∀ j ∈ js, m ≤ j → ∃ D r,
      Γ[j-m]? = some D ∧ Δ[j-m]? = some (change f r D) ∧
      Decl r D ∧ (r = k ∨ (r = k+1 ∧ span X ≤ k+1 ∧ Above (k+1) f))

theorem Slots.push (s : Slots f k X js (m+1) Γ Δ)
    (d : Decl r D) (q : r = k ∨ (r = k+1 ∧ span X ≤ k+1 ∧ Above (k+1) f)) :
    Slots f k X js m (D::Γ) (change f r D::Δ) := by
  intro j e b
  by_cases a : j = m
  · subst j
    exact ⟨_,_,by simp,by simp,d,q⟩
  obtain ⟨B,l,v,w,x,y⟩ := s j e (by omega)
  rw [show j-m=j-(m+1)+1 by omega]
  exact ⟨_,_,by simpa using v,by simpa using w,x,y⟩

theorem children (c : PairwiseRel (Moves f n) js ts) (b : n ≤ k) (a : Above k f)
    (s : Slots f k X js 0 Γ Δ) (z : Carry f k X Γ Δ t) :
    Carry f k X Γ Δ (apps t ts) := by
  induction c generalizing t with
  | nil => exact z
  | @cons j u js ts h _ ih =>
    apply ih (t := app t u) (fun i e => s i (List.mem_cons_of_mem _ e))
    apply z.app
    intro D g v
    obtain ⟨B,r,p,q,x,eq|⟨eq,l,A⟩⟩ := s j List.mem_cons_self (Nat.zero_le _)
    · subst r
      exact h k b a Γ Δ B D p q x g.1 v
    · subst r
      have e := g.2 l
      have t' := h (k+1) (by omega) A Γ Δ B D p q x (small_demand (by omega)) v
      rwa [change_small e,← change_small (Nat.le_succ_of_le e)]

/-- Under the block of lambdas, the head stays fixed while the
remaining binder indices count down. -/
theorem block (c : PairwiseRel (Moves f n) js ts) (t : PairwiseRel (TreeAt w n) js ts)
    (b : n ≤ k) (a : Above k f) (x : Decl (k+1) X)
    (v : Γ[i]? = some X) (z : Δ[i]? = some (change f (k+1) X))
    (j : ∀ u, u < m → u ∈ js) (s : Slots f k X js m Γ Δ)
    (guard : Above (k+1) f ∨ acceptsEndless Y = true)
    (y : Demand (k+1) Y) (h : Has Γ (branch i m ts) Y) :
    Has Δ (branch i m ts) (change f (k+1) Y) := by
  induction m generalizing i Γ Δ Y with
  | zero =>
    have g := children c b a s (start v z x)
    exact change_parts.mpr fun _ e => (g _ h _ e).2
  | succ m ih =>
    have below : ∀ u, u < m → u ∈ js := fun _ e => j _ (by omega)
    induction Y with
    | top => exact .top
    | q => exact (has_lam_q h).elim
    | meet A B l r =>
      exact .intro (l (guard.imp_right fun e => (Bool.and_eq_true_iff.mp e).1) y.1 (.fst h))
        (r (guard.imp_right fun e => (Bool.and_eq_true_iff.mp e).2) y.2 (.snd h))
    | arr A B =>
      unfold branch at h ⊢
      rw [show i+(m+1)=i+1+m by omega] at h ⊢
      exact .lam (ih (i := i+1) (by simpa using v) (by simpa using z) below
        (s.push y.1 (.inl rfl)) guard y.2 (has_lam_arr h))
    | p d =>
      have full : Above (k+1) f := guard.resolve_right (by intro h; cases h)
      by_cases small : span X ≤ k+1
      · unfold branch at h ⊢
        rw [show i+(m+1)=i+1+m by omega] at h ⊢
        obtain ⟨A,B,u,g⟩ := has_lam_p h
        exact .perm (full.change_link u) (ih (i := i+1) (by simpa using v)
          (by simpa using z) below (s.push (.inr ⟨_,_,u⟩) (.inr ⟨rfl,small,full⟩))
          (.inl full) (link_demand u _) g)
      · obtain ⟨l,W,r⟩ := x.resolve_left small
        match l with
        | 0 => cases r; exact (small (Nat.zero_le _)).elim
        | 1 =>
          obtain ⟨l,r',rfl,_⟩ := link_row r
          rw [change,plain_rename (Joint.plain_link r).1,trim_row] at z
          obtain ⟨le,e⟩ := (Deep.row_marker v).mp h
          apply (Deep.row_marker (j := f d) z).mpr
          have := full d
          exact ⟨le,by omega⟩
        | _+2 => exact (Deep.clash v r t (j m (Nat.lt_succ_self _)) h).elim

theorem tree (g : TreeAt w n i t) : Moves f n i t := by
  induction n generalizing i t with
  | zero =>
    change t = var i at g
    subst t
    intro k _ _ Γ Δ X Y v z _ _ h
    apply change_parts.mpr
    intro A e
    rcases origins h e with ⟨_,_,eq,u,p⟩|⟨_,_,_,_,eq,_⟩|⟨_,eq⟩ <;> cases eq
    cases Option.some.inj (v.symm.trans u)
    exact change_parts.mp (.var z) _ p
  | succ n ih =>
    obtain ⟨m,js,ts,_,p,c,rfl⟩ := g
    rintro (_|k) b a Γ Δ X Y v z x y h
    · exact (Nat.not_succ_le_zero _ b).elim
    exact block (c.mono fun _ _ u => ih u) c (Nat.le_of_succ_le_succ b)
      (a.down (Nat.le_succ _)) x v z
      (fun _ e => p.mem_iff.mpr (List.mem_range.mpr e))
      (fun j e l => (Nat.not_le_of_lt (List.mem_range.mp (p.mem_iff.mp e)) l).elim) (.inl a) y h

/-- Coverage requires the widest sample to pass. At that point no
marker can be demanded on the result spine at the root. This saves
one unit before varying the indices. The unguarded version works too
if the substitution preserves one additional low index. -/
theorem root (g : TreeAt w k 0 t) (a : Above (k-1) f) (s : span A ≤ k)
    (guard : Above k f ∨ Deep.capTest A = true)
    (h : Has [] (lam t) A) : Has [] (lam t) (rename f A) := by
  induction A with
  | top => exact .top
  | q => exact (has_lam_q h).elim
  | p j => exact characterization.mp g.finite.hereditary (f j)
  | meet X Y x y =>
    rw [span] at s
    exact .intro
      (x (Nat.max_le.mp s).1 (guard.imp_right fun e => (Bool.and_eq_true_iff.mp e).1) (.fst h))
      (y (Nat.max_le.mp s).2 (guard.imp_right fun e => (Bool.and_eq_true_iff.mp e).2) (.snd h))
  | arr X Y =>
    rw [span] at s
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ s).elim
    | succ k =>
      obtain ⟨m,js,ts,_,p,c,rfl⟩ := g
      have b := Nat.max_le.mp (Nat.le_of_succ_le s)
      have u := block (X := X) (Y := Y) (k := k) (i := 0)
        (Γ := [X]) (Δ := [change f (k+1) X])
        (c.mono fun _ _ v => tree v) c (Nat.le_refl _) a (.inl b.1) rfl rfl
        (fun _ e => p.mem_iff.mpr (List.mem_range.mpr e))
        (fun _ e l => (Nat.not_le_of_lt (List.mem_range.mp (p.mem_iff.mp e)) l).elim)
        guard (small_demand b.2) (has_lam_arr h)
      rw [change_small b.1,change_small b.2] at u
      exact .lam u

def Covers (A : Ty) := ∀ t, Closed t → Hereditary t → Has [] t A

/-- Any simultaneous substitution of large indices by large indices
preserves coverage, including substitutions identifying distinct names. -/
theorem covers_rename (a : Above (span A - 1) f) (h : Covers A) : Covers (rename f A) := by
  apply Deep.width_iff.mpr
  rw [span_rename]
  have q : Deep.Basis (span A) 0 0 (cap 0 (span A)) := by
    cases span A with
    | zero => rfl
    | succ => exact .inl rfl
  have pass := (Deep.capTest_iff q.bound (Nat.le_refl (span A))).mpr
    (h _ q.bound.closed q.bound.finite.hereditary)
  exact fun _ g => root g a (Nat.le_refl _) (.inr pass) (h _ g.closed g.finite.hereditary)

end HP.Marker
