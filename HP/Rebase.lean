import HP.Beyond

/-! A canonical child has just one external head. Move that head to
    any other index, keeping the children under its lambdas unchanged. -/
namespace HP.Joint
open Ty Tm Decision Uniform Fixed Family

inductive SameAt : List Ty → Tm → List Ty → Tm → Prop where
  | var : Γ[i]? = Δ[j]? → SameAt Γ (var i) Δ (var j)
  | app : SameAt Γ f Δ g → SameAt Γ t Δ u → SameAt Γ (app f t) Δ (app g u)
  | lam : (∀ X, SameAt (X::Γ) t (X::Δ) u) → SameAt Γ (lam t) Δ (lam u)

theorem SameAt.symm (p : SameAt Γ t Δ u) : SameAt Δ u Γ t := by
  induction p with
  | var v => exact .var v.symm
  | app _ _ l r => exact .app l r
  | lam _ ih => exact .lam ih

theorem SameAt.move (p : SameAt Γ t Δ u) (h : Has Γ t A) : Has Δ u A := by
  induction h generalizing Δ u with
  | var v => cases p with | var e => exact .var (e.symm.trans v)
  | app _ _ ih jh => cases p with | app f x => exact .app (ih f) (jh x)
  | lam _ ih => cases p with | lam f => exact .lam (ih (f _))
  | perm r _ ih => cases p with | lam f => exact .perm r (ih (f _))
  | intro _ _ ih jh => exact .intro (ih p) (jh p)
  | fst _ ih => exact .fst (ih p)
  | snd _ ih => exact .snd (ih p)
  | top => exact .top

theorem SameAt.typed (p : SameAt Γ t Δ u) : Has Γ t A ↔ Has Δ u A :=
  ⟨p.move,p.symm.move⟩

theorem same_scoped (s : Scoped k t) (v : ∀ j, j < k → Γ[j]? = Δ[j]?) : SameAt Γ t Δ t := by
  induction t generalizing Γ Δ k with
  | var => exact .var (v _ s)
  | app _ _ ih jh => exact .app (ih s.1 v) (jh s.2 v)
  | lam t ih =>
    apply SameAt.lam
    intro A
    apply ih (k := k+1) s
    intro j h
    cases j with
    | zero => rfl
    | succ j => simpa using v j (Nat.lt_of_succ_lt_succ h)

theorem same_args (h : PairwiseRel (TreeAt w d) xs ts)
    (l : ∀ j ∈ xs, j < m) (e : ∀ j, j < m → Γ[j]? = Δ[j]?) (f : SameAt Γ a Δ b) :
    SameAt Γ (apps a ts) Δ (apps b ts) := by
  induction h generalizing a b with
  | nil => exact f
  | cons r _ ih =>
    exact ih (fun _ k => l _ (List.mem_cons_of_mem _ k))
      (.app f (same_scoped (r.valid.2 m (l _ List.mem_cons_self)) e))

theorem same_lams (n : Nat) (p : ∀ ds : List Ty, ds.length = n →
    SameAt (ds ++ Γ) t (ds ++ Δ) u) : SameAt Γ (lams n t) Δ (lams n u) := by
  induction n generalizing Γ Δ with
  | zero => exact p [] rfl
  | succ n ih =>
    apply SameAt.lam
    intro A
    apply ih
    intro ds h
    simpa using p (ds ++ [A]) (by simp [h])

def Real (i : Nat) (t : Tm) := ∃ w d, TreeAt w d i t
abbrev Child := { t : Tm // Real 0 t }

theorem Real.tree (h : Real i t) : Tree i t := by
  obtain ⟨_,_,a⟩ := h
  refine ⟨fun j u => ∃ n, Height n j u,⟨_,a.valid.1⟩,?_⟩
  rintro j u ⟨_|n,b⟩
  · cases b
  · exact Node.mono b fun _ _ c => ⟨_,c⟩

theorem relabel (a : Real i t) (j : Nat) :
    ∃ u, Real j u ∧ ∀ Γ Δ : List Ty, Γ[i]? = Δ[j]? → SameAt Γ t Δ u := by
  obtain ⟨w,d,g⟩ := a
  cases d with
  | zero =>
    change t = var i at g
    subst t
    exact ⟨var j,⟨0,0,rfl⟩,fun _ _ e => .var e⟩
  | succ d =>
    obtain ⟨m,xs,ts,b,p,c,rfl⟩ := g
    refine ⟨branch j m ts,⟨w,d+1,m,xs,ts,b,p,c,rfl⟩,?_⟩
    intro Γ Δ v
    apply same_lams
    intro ds len
    apply same_args (m := m) c (fun _ k => List.mem_range.mp (p.mem_iff.mp k))
    · intro x l
      rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · apply SameAt.var
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        show i+m-ds.length=i by omega,show j+m-ds.length=j by omega]
      exact v

def sat (t : Child) (a : Request) := accepts t.val a

instance satDecidable : DecidableRel sat := fun t a =>
  decidable_of_iff (Fixed.test (lam t.val) (.arr a.1 a.2) = true) (by
    obtain ⟨_,_,g⟩ := t.property
    rw [test_iff (t := lam t.val) g.normal]
    exact ⟨has_lam_arr,fun h => .lam h⟩)

theorem sat_iff : (∀ t, ∃ a ∈ xs, sat t a) ↔ Covers xs := by
  constructor
  · intro h u g
    obtain ⟨w,t,c,p⟩ := finite_profile xs g
    obtain ⟨a,k,v⟩ := h ⟨t,w,_,c⟩
    exact ⟨a,k,(p a k).mp v⟩
  · exact fun h t => h t.val t.property.tree

end HP.Joint
