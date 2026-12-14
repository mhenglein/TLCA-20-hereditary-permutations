import HP.Trio
import HP.MarkerTransfer

/-! A single varying marker can distinguish arbitrarily large consecutive
indices as the span grows. Following domains down to top forces an exact
relation depth. -/
namespace HP.MarkerExample
open Tm Ty Decision Fixed Joint

def chain : Nat → Ty
  | 0 => top
  | n+1 => arr (chain n) (q n)

theorem chain_span (n : Nat) : span (chain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain,span,ih]

private theorem tag_lt (h : j ∈ (chain n).tags) : j < n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rcases List.mem_append.mp h with a|a
    · exact Nat.lt_succ_of_lt (ih a)
    · cases List.mem_singleton.mp a
      exact Nat.lt_succ_self _

private theorem self_link (n : Nat) : Rel n (chain n) (chain n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    let z : Link := (chain n,chain n)
    have g : ∀ x ∈ [z], Rel n x.1 x.2 := by
      intro x h
      cases List.mem_singleton.mp h
      exact ih
    have s : Separate n [z] := by
      refine ⟨?_,by simp⟩
      intro x h e
      cases List.mem_singleton.mp h
      exact Nat.lt_irrefl n (tag_lt (n := n) ((List.mem_append.mp e).elim id id))
    exact .next g s (.refl _)

private theorem exact_depth (r : Rel d X Y) (x : X = chain n) (y : Y = chain n) :
    d = n := by
  induction n generalizing d X Y with
  | zero =>
    cases d with
    | zero => rfl
    | succ => exact ((linked_heads r).2.2.1 x).elim
  | succ n ih =>
    cases r with
    | zero => cases x
    | @next xs ys d k a _ p =>
      have l := (arrows_inj (bs := [chain n]) x).1
      have h := (arrows_inj (bs := [chain n]) y).1
      obtain ⟨z,m,e⟩ := List.mem_map.mp (show chain n ∈ xs.map Prod.fst by
        rw [h]; exact List.mem_cons_self)
      have f : z.2 ∈ ys.map Prod.snd := List.mem_map_of_mem (p.mem_iff.mpr m)
      rw [l] at f
      exact congrArg Nat.succ (ih (a z m) e (List.mem_singleton.mp f))

theorem chain_iff : Rel d (chain n) (chain n) ↔ d = n :=
  ⟨fun h => exact_depth h rfl rfl,fun e => e.symm ▸ self_link n⟩

def D (n : Nat) :=
  meet (q 0) (meet (arr (chain n) (chain n)) (arr (arr top top) (q 0)))

def demands (s : Nat) := [q 0,arr top (arr top top),arr top (q 0),p s]

def target (n s : Nat) := encode (D n) (demands s)

private theorem supplied_tag (n s : Nat) : supplied (D n) (demands s) = true := by
  rfl

theorem target_span (h : 0 < n) : span (target n s) = n+3 := by
  rw [target,encode,if_pos (supplied_tag n s)]
  simp only [head,allTwo,demands,D,Uniform.two,span,chain_span]
  omega

/-- The free variable, wide branches and unary branches with a nontrivial
child each have a fixed demand. The remaining unary test uses the chain link. -/
private theorem cover (e : s+1 = n) : Covers (goals (D n) (demands s)) := by
  apply goals_iff.mpr
  intro u g
  obtain ⟨m,ts,h,js,o,c⟩ := tree_iff.mp g 1
  have len := c.length_eq.symm.trans (o.length_eq.trans List.length_range)
  match m with
  | 0 =>
    cases List.eq_nil_of_length_eq_zero len
    exact ⟨q 0,by simp [demands],h.steps.typed.mpr (.fst (.var (i := 0) (A := D n) rfl))⟩
  | 1 =>
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp len
    cases singleton_labels o
    cases c with
    | cons v _ =>
      obtain ⟨l,us,w,is,p',a⟩ := v
      cases l with
      | zero =>
        cases List.eq_nil_of_length_eq_zero
          (a.length_eq.symm.trans (p'.length_eq.trans List.length_range))
        refine ⟨p s,by simp [demands],h.steps.typed.mpr ?_⟩
        exact .perm (chain_iff.mpr e) (.app
          (.fst (.snd (.var (i := 1) (A := D n) rfl))) (w.steps.typed.mpr (.var rfl)))
      | succ =>
        refine ⟨arr top (q 0),by simp [demands],h.steps.typed.mpr ?_⟩
        exact .lam (.app (.snd (.snd (.var (i := 1) (A := D n) rfl)))
          (w.steps.typed.mpr (.lam .top)))
  | _+2 => exact ⟨arr top (arr top top),by simp [demands],h.steps.typed.mpr (.lam (.lam .top))⟩

/-- A variable supplied by a link or by top cannot have type Ω → Ω. -/
private theorem unary (b : Plain B) (h : Has [B,D n] (app (var 1) (var 0)) A)
    (e : T ∈ parts A) : chain n ∈ parts B ∧ T = chain n := by
  rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,X,Y,z,f,u,v⟩|⟨_,z⟩ <;> cases z
  rcases origins f (B := arr X Y) List.mem_cons_self with
    ⟨_,F,z,r,p'⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
  cases Option.some.inj (show some (D n) = some F from r)
  have from_var (a : X ∈ parts X) : X ∈ parts B := by
    rcases origins u a with ⟨_,E,z,l,m⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    cases Option.some.inj (show some B = some E from l)
    exact m
  simp [D,parts] at p'
  rcases p' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases n with
    | zero => cases v
    | succ => exact ⟨from_var List.mem_cons_self,List.mem_singleton.mp v⟩
  · have bad := from_var List.mem_cons_self
    cases b with
    | top => cases bad
    | tag => cases List.mem_singleton.mp bad
    | arrow _ _ z => cases List.mem_singleton.mp bad; exact (z rfl).elim

def child := branch 0 1 [var 0]

/-- The same closed normal tree λh z. h (λw. z w) detects every mismatch. -/
def witness := lam (branch 0 1 [child])

private theorem sample : TreeAt 1 2 0 (branch 0 1 [child]) :=
  ⟨1,[0],_,Nat.le_refl _,.refl _,.cons
    ⟨1,[0],_,Nat.le_refl _,.refl _,.cons rfl .nil,rfl⟩ .nil,rfl⟩

private theorem needed (e : Y ∈ demands s) (h : Has [D n] child Y) : s+1 = n := by
  simp only [demands,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact (has_lam_q h).elim
  · cases (unary .top (has_lam_arr h) List.mem_cons_self).1
  · cases (unary .top (has_lam_arr h) List.mem_cons_self).1
  · obtain ⟨A,B,r,t⟩ := has_lam_p h
    have q : parts A = [A] ∧ parts B = [B] := by
      cases r
      exact ⟨Deep.chain_parts ..,Deep.chain_parts ..⟩
    obtain ⟨v,b⟩ := unary (plain_link r).1 t
      (show B ∈ parts B by rw [q.2]; exact List.mem_cons_self)
    rw [q.1] at v
    exact exact_depth r (List.mem_singleton.mp v).symm b

private theorem required (h : Has [] witness (target n s)) : s+1 = n := by
  rw [target,encode,if_pos (supplied_tag n s)] at h
  let H := head (D n) (demands s)
  have a : Has [D n,H] (app (var 1) child) (arr top top) := has_lam_arr (has_lam_arr h)
  rcases origins a (B := arr top top) List.mem_cons_self with
    ⟨_,_,z,_⟩|⟨_,_,X,Y,z,f,u,_⟩|⟨_,z⟩ <;> cases z
  rcases origins f (B := arr X Y) List.mem_cons_self with
    ⟨_,F,z,r,p'⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
  cases Option.some.inj (show some H = some F from r)
  have v : Has [D n] child X := lower_child (by simp [Scoped,child,branch,apps,lams]) u
  rcases head_parts p' with e|⟨Z,m,e⟩
  · cases (Ty.arr.inj e).1
    exact (has_lam_q (.fst v)).elim
  · cases (Ty.arr.inj e).1
    exact needed m v

theorem coverage_iff : Family.Common (target n s) ↔ s+1 = n :=
  ⟨fun h => required (h _ sample.closed sample.finite),fun e => encode_iff.mpr (cover e)⟩

theorem witness_iff : Has [] witness (target n s) ↔ s+1 = n :=
  ⟨required,fun e => coverage_iff.mpr e _ sample.closed sample.finite⟩

theorem universal_iff :
    (∀ t, Closed t → Hereditary t → Has [] t (target n s)) ↔ s+1 = n :=
  Coverage.common_iff.symm.trans coverage_iff

/-- The only marker changes from index k to index k+1. Both types have
span k+4, so no index bound independent of the shape suffices. -/
theorem separate (k : Nat) :
    span (target (k+1) k) = k+4 ∧ span (target (k+1) (k+1)) = k+4 ∧
    (∀ t, Closed t → Hereditary t → Has [] t (target (k+1) k)) ∧
    Counter (target (k+1) (k+1)) witness ∧ Normal witness :=
  ⟨target_span (Nat.zero_lt_succ _),target_span (Nat.zero_lt_succ _),universal_iff.mpr rfl,
    ⟨sample.closed,sample.finite,fun h => Nat.succ_ne_self _ (required h)⟩,sample.normal⟩

private theorem rename_chain (f : Nat → Nat) (n : Nat) :
    Marker.rename f (chain n) = chain n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,Marker.rename,ih]; rfl

theorem rename_target (f : Nat → Nat) (n s : Nat) :
    Marker.rename f (target n s) = target n (f s) := by
  rw [target,target,encode,encode,if_pos (supplied_tag ..),if_pos (supplied_tag ..)]
  simp only [head,allTwo,D,demands,Uniform.two,Marker.rename,rename_chain]

/-- At span k+4, a uniform high-index substitution theorem must start
at index k+1 or higher. The upper bound is two larger. -/
theorem lower (k : Nat)
    (h : ∀ A, span A = k+4 → ∀ f, Marker.Above b f →
      Marker.Covers A → Marker.Covers (Marker.rename f A)) : k+1 ≤ b := by
  by_cases e : k < b
  · exact e
  let f := fun j => if j = k then k+1 else j
  have a : Marker.Above b f := by
    intro j
    unfold f
    split
    · rename_i v
      subst j
      have le := Nat.le_of_not_gt e
      exact .inr ⟨le,Nat.le_succ_of_le le⟩
    · exact .inl rfl
  obtain ⟨s,_,c,⟨z,g,bad⟩,_⟩ := separate k
  have u := h _ s f a c _ z g.hereditary
  rw [rename_target,show f k = k+1 by simp [f]] at u
  exact (bad u).elim

end HP.MarkerExample
