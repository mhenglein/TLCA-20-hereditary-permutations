import HP.FixedDecision

/-! Canonical finite trees with independent height and width bounds. -/
namespace HP.Fixed
open Decision Tm

/-- d counts edges. A bare variable has height one in HP.Height. -/
def TreeAt (n : Nat) : Nat → Candidate
  | 0 => fun i t => t = var i
  | d+1 => fun i t => ∃ m xs us, m ≤ n ∧ xs.Perm (List.range m) ∧
      PairwiseRel (TreeAt n d) xs us ∧ t = branch i m us

theorem TreeAt.widen (a : TreeAt n d i t) (b : n ≤ r) : TreeAt r d i t := by
  induction d generalizing i t with
  | zero => exact a
  | succ d ih =>
    obtain ⟨m,xs,us,h,p,c,e⟩ := a
    exact ⟨m,xs,us,Nat.le_trans h b,p,c.mono fun _ _ v => ih v,e⟩

theorem TreeAt.valid (a : TreeAt n d i t) :
    Height (d+1) i t ∧ ∀ k, i < k → Scoped k t := by
  induction d generalizing i t with
  | zero =>
    change t = var i at a
    subst t
    exact ⟨var_height _,fun _ e => e⟩
  | succ d ih =>
    obtain ⟨_,_,_,_,p,c,rfl⟩ := a
    exact branch_valid p (c.mono fun _ _ v => ih v)

theorem TreeAt.closed (a : TreeAt n d 0 t) : Closed (lam t) :=
  a.valid.2 1 (Nat.zero_lt_succ 0)

theorem TreeAt.finite (a : TreeAt n d 0 t) : FiniteHP (lam t) :=
  ⟨_,_,.refl,a.valid.1⟩

theorem normal_apps (v : PairwiseRel (fun _ t => Normal t) xs us)
    (q : Headed f) (h : Normal f) : Normal (apps f us) := by
  induction v generalizing f with
  | nil => exact h
  | cons a _ ih => exact ih (f := app f _) trivial ⟨q,h,a⟩

theorem normal_lams (m : Nat) (h : Normal u) : Normal (lams m u) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih

theorem TreeAt.normal (a : TreeAt n d i t) : Normal t := by
  induction d generalizing i t with
  | zero =>
    change t = var i at a
    subst t
    trivial
  | succ d ih =>
    obtain ⟨_,_,_,_,_,c,rfl⟩ := a
    exact normal_lams _ (normal_apps (c.mono fun _ _ v => ih v) trivial trivial)

def ReducesTo (d i : Nat) (t : Tm) :=
  ∃ n u, TreeAt n d i u ∧ Steps t u

theorem under_apps (ts : List Tm) (h : Steps r s) : Steps (apps r ts) (apps s ts) := by
  induction ts generalizing r s with
  | nil => exact h
  | cons _ _ ih => exact ih h.left

theorem children_reduce (h : PairwiseRel (ReducesTo d) xs ts) :
    ∃ n us, PairwiseRel (TreeAt n d) xs us ∧ ∀ f, Steps (apps f ts) (apps f us) := by
  induction h with
  | nil => exact ⟨0,[],.nil,fun _ => .refl⟩
  | @cons i t xs ts a _ ih =>
    obtain ⟨n,u,g,w⟩ := a
    obtain ⟨m,us,c,v⟩ := ih
    refine ⟨max n m,u::us,.cons (g.widen (Nat.le_max_left ..))
      (c.mono fun _ _ x => x.widen (Nat.le_max_right ..)),?_⟩
    intro f
    apply Steps.trans _ (v (app f u))
    change Steps (apps (app f t) ts) _
    exact under_apps ts w.right

theorem under_lams (m : Nat) (s : Steps t u) : Steps (lams m t) (lams m u) := by
  induction m with
  | zero => exact s
  | succ _ ih => exact ih.lam

/-- Finite height is stated up to head reductions. Reduce all children as well,
    obtaining a normal tree of the same height bound and some finite width. -/
theorem normalize (h : Height (d+1) i t) : ReducesTo d i t := by
  induction d generalizing i t with
  | zero =>
    obtain ⟨m,ts,w,xs,p,c⟩ := h
    cases c with
    | nil =>
      have z : m = 0 := by simpa using p.length_eq.symm
      subst m
      exact ⟨0,_,rfl,w.steps⟩
    | cons a => cases a
  | succ d ih =>
    obtain ⟨m,ts,w,xs,p,c⟩ := h
    obtain ⟨n,us,v,e⟩ := children_reduce (d := d) (c.mono fun _ _ g => ih g)
    exact ⟨max m n,_,⟨m,xs,us,Nat.le_max_left ..,p,
      v.mono (fun _ _ a => a.widen (Nat.le_max_right ..)),rfl⟩,
      w.steps.trans (under_lams m (e _))⟩

theorem finite_normal (h : FiniteHP t) :
    ∃ n d u, TreeAt n d 0 u ∧ Steps t (lam u) := by
  obtain ⟨b,n,e,g⟩ := h
  cases n with
  | zero => cases g
  | succ d =>
    obtain ⟨n,u,v,a⟩ := normalize g
    exact ⟨n,d,u,v,e.steps.trans a.lam⟩

end HP.Fixed
