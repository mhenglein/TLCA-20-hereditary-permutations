import HP.MatchPlan

/-! At a closed, normal marker abstraction every observed head gives
    one index. Above the last observed level the indices must match
    the local binders bijectively. At that last level only arity matters. -/
namespace HP.Matching
open Constraint Decision Fixed Tm

def PrefixAt (w : Nat) : Nat → Candidate
  | 0 => fun _ _ => True
  | d+1 => fun i t => ∃ m js ts, m ≤ w ∧ js.Perm (List.range m) ∧
      PairwiseRel (PrefixAt w d) js ts ∧ t = branch i m ts

def unpack : Tm → Nat × Tm × List Tm
  | lam t => let a := unpack t; (a.1 + 1,a.2)
  | t => (0,unroll t [])

private theorem roll (t : Tm) (ts : List Tm) :
    apps (unroll t ts).1 (unroll t ts).2 = apps t ts := by
  induction t generalizing ts with
  | app f u ih _ => exact ih (u::ts)
  | _ => rfl

theorem unpack_ok (t : Tm) : t = lams (unpack t).1 (apps (unpack t).2.1 (unpack t).2.2) := by
  induction t with
  | lam _ h => exact congrArg lam h
  | var => rfl
  | app f u => exact (roll (app f u) []).symm

theorem unpack_branch (i m : Nat) (ts : List Tm) :
    unpack (branch i m ts) = (m,var (i+m),ts) := by
  suffices ∀ j, unpack (lams m (apps (var j) ts)) = (m,var j,ts) from this (i+m)
  intro j
  induction m with
  | zero =>
    have g : unpack (apps (var j) ts) = (0,unroll (apps (var j) ts) []) := by
      have h := (neu_stop j ts).2
      cases e : apps (var j) ts with
      | lam => exact (h _ e).elim
      | _ => rfl
    simpa [lams,unroll_apps,unroll] using g
  | succ m ih => rw [lams,unpack,ih]

/-- Consume one occurrence of each index. This also gives a direct
    constructive proof of the multiset check. -/
def indices : List Nat → List Nat → Bool
  | [], ys => ys.isEmpty
  | i::is, ys => ys.contains i && indices is (ys.erase i)

theorem indices_iff (xs ys : List Nat) : indices xs ys = true ↔ xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true rfl .nil
    | cons => exact iff_of_false (by intro h; cases h) (fun h => by cases h.length_eq)
  | cons x xs ih =>
    rw [indices,Bool.and_eq_true,List.contains_iff_mem,ih]
    constructor
    · exact fun ⟨m,p⟩ => (p.cons x).trans (take_label m).symm
    · intro h
      have m := h.mem_iff.mp List.mem_cons_self
      exact ⟨m,(h.trans (take_label m)).cons_inv⟩

def childMatch (d m : Nat) (f : Tm → Option Nat) (ts : List Tm) : Bool :=
  if d = 0 then decide (ts.length = m)
  else (ts.mapM f).any fun js => indices js (List.range m)

/-- The external de Bruijn index of the root, if the observed
    subtree passes. No witness or ordering is generated here. -/
def lead (w : Nat) : Nat → Tm → Option Nat
  | 0, _ => none
  | d+1, t =>
    match unpack t with
    | (m,var j,ts) =>
      if m ≤ j ∧ m ≤ w ∧ childMatch d m (lead w d) ts then some (j-m) else none
    | _ => none

private theorem gather {f : Tm → Option Nat} {r : Nat → Tm → Prop}
    (e : ∀ i t, f t = some i ↔ r i t) (ts : List Tm) (js : List Nat) :
    ts.mapM f = some js ↔ PairwiseRel r js ts := by
  induction ts generalizing js with
  | nil => cases js <;> simp [show PairwiseRel r [] [] from .nil] <;> intro h <;> cases h
  | cons t ts ih =>
    rw [List.mapM_cons]
    change (f t).bind (fun i => (ts.mapM f).bind (fun xs => some (i::xs))) = some js ↔ _
    simp only [Option.bind_eq_some_iff,Option.some.injEq,e,ih]
    constructor
    · rintro ⟨i,h,xs,p,rfl⟩; exact .cons h p
    · intro h; cases h with | cons h p => exact ⟨_,h,_,p,rfl⟩

private theorem last (len : js.length = ts.length) :
    PairwiseRel (PrefixAt w 0) js ts := by
  induction js generalizing ts with
  | nil => cases ts with | nil => exact .nil | cons => cases len
  | cons j js ih =>
    cases ts with
    | nil => cases len
    | cons => exact .cons trivial (ih (Nat.succ.inj len))

private theorem childMatch_iff
    (e : 0 < d → ∀ i t, f t = some i ↔ PrefixAt w d i t) :
    childMatch d m f ts = true ↔
      ∃ js, js.Perm (List.range m) ∧ PairwiseRel (PrefixAt w d) js ts := by
  unfold childMatch
  split
  · rename_i h
    subst d
    rw [decide_eq_true_eq]
    refine ⟨fun l => ⟨_,.refl _,last (by rw [List.length_range,l])⟩,?_⟩
    rintro ⟨_,p,g⟩
    rw [← g.length_eq,p.length_eq,List.length_range]
  · rename_i h
    have some_iff (u : Option (List Nat)) :
        (u.any fun js => indices js (List.range m)) = true ↔
          ∃ js, u = some js ∧ indices js (List.range m) = true := by
      cases u <;> simp [Option.any]
    simp only [some_iff,indices_iff,gather (e (Nat.pos_of_ne_zero h))]
    exact exists_congr fun _ => and_comm

theorem lead_iff (pos : 0 < d) (i : Nat) (t : Tm) :
    lead w d t = some i ↔ PrefixAt w d i t := by
  induction d generalizing i t with
  | zero => cases pos
  | succ d ih =>
    constructor
    · intro h
      have u := unpack_ok t
      rw [lead] at h
      cases a : unpack t with
      | mk m p =>
        rcases p with ⟨j,ts⟩
        rw [a] at h u
        cases j with
        | var j =>
          dsimp only at h u
          split at h
          · rename_i b
            obtain ⟨l,g,c⟩ := b
            cases h
            obtain ⟨js,p,r⟩ := (childMatch_iff ih).mp c
            exact ⟨m,js,ts,g,p,r,by rw [branch,Nat.sub_add_cancel l]; exact u⟩
          · cases h
        | _ => cases h
    · rintro ⟨m,js,ts,g,p,r,rfl⟩
      have c := (childMatch_iff ih).mpr ⟨js,p,r⟩
      simp [lead,unpack_branch,g,c]

private def neutral : Tm → Bool
  | .lam _ => false
  | _ => true

def eligible (k : Nat) : Tm → Bool
  | var i => decide (i < k)
  | lam t => eligible (k+1) t
  | app f a => neutral f && eligible k f && eligible k a

theorem eligible_iff : eligible k t = true ↔ Scoped k t ∧ Normal t := by
  induction t generalizing k with
  | var => simp [eligible,Scoped,Normal]
  | lam t ih => exact ih
  | app f a ih jh =>
    rw [eligible,Bool.and_eq_true,Bool.and_eq_true,ih,jh,Normal,Scoped]
    cases f <;> simp [Headed,neutral,and_assoc,and_comm,and_left_comm]

private theorem weak_false (n : Normal t) (a : Weak t u) : False := by
  induction a with
  | beta => exact n.1
  | left _ ih => exact ih n.2.1

private theorem stays (n : Normal t) (a : WH t u) : t = u := by
  cases a with
  | refl => rfl
  | step h _ => exact (weak_false n h).elim

private theorem head_fixed (n : Normal t) (a : Head t m j ts) :
    t = lams m (apps (var j) ts) := by
  induction a with
  | neu h => exact stays n h
  | lam h _ ih =>
    cases stays n h
    exact congrArg lam (ih n)

private theorem normal_args (n : Normal t) (u : t = lams m (apps f ts)) :
    ∀ a ∈ ts, Normal a := by
  subst t
  suffices Normal (apps f ts) → ∀ a ∈ ts, Normal a by
    apply this
    induction m with
    | zero => exact n
    | succ m ih => exact ih n
  clear n
  induction ts generalizing f with
  | nil => simp
  | cons a ts ih =>
    have take (t : Tm) (us : List Tm) (s : Normal (apps t us)) : Normal t := by
      induction us generalizing t with
      | nil => exact s
      | cons v vs i => exact (i (app t v) s).2.1
    intro g x h
    rcases List.mem_cons.mp h with rfl|p
    · exact (take (app f _) ts g).2.2
    · exact ih (f := app f a) g x p

private theorem with_normal {R : Ty → Tm → Prop} (a : PairwiseRel R xs ts)
    (n : ∀ u ∈ ts, Normal u) : PairwiseRel (fun A t => R A t ∧ Normal t) xs ts := by
  induction a with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons ⟨r,n _ List.mem_cons_self⟩ (ih (fun _ m => n _ (List.mem_cons_of_mem _ m)))

/-- Read just the active arguments. Cancel the unused suffix by
    separation before assigning a distinct slot to each child. -/
theorem read_prefix (n : Normal t) (r : Shape w d a b) (g : SimpleCtx Γ)
    (loc : Isolated Γ i (a,b)) (h : Has Γ t b) : PrefixAt w d i t := by
  induction d generalizing Γ i t a b with
  | zero => trivial
  | succ d ih =>
    cases r with
    | @next xs ys _ k links sep perm len =>
      have rel (x) (m : x ∈ xs) := (links x m).rel
      obtain ⟨l,j,ts,head⟩ := has_head_q h
      obtain ⟨as,bs,rfl,rfl,v⟩ := Head.strip head h
      change Isolated Γ i (parent (as ++ bs) ys k) at loc
      have sg := extend_simple g (as := as) (fun x m => rel x (List.mem_append_left _ m))
      obtain ⟨ds,lookup,args⟩ := spine_q sg v
      have idHead := loc.outer sep perm lookup
      subst j
      rw [extend_old, loc.atSlot] at lookup
      have split := (arrows_inj (Option.some.inj lookup)).1
      obtain ⟨us,vs,rfl,rfl,tailEq⟩ := List.map_eq_append_iff.mp split
      have active := active_perm perm sep rel tailEq
      obtain ⟨zs,e,p,slots⟩ := label_perm active
      have u := head_fixed n head
      have normal := normal_args n u
      refine ⟨_,_,ts,?_,p,?_,u⟩
      · rw [List.length_append] at len
        exact Nat.le_trans (Nat.le_add_right _ _) len
      have args' : PairwiseRel (fun A t => Has (extend as Γ) t A)
          (zs.map (fun z => z.2.2)) ts := by
        have eq : zs.map (fun z => z.2.2) = (zs.map Prod.snd).map Prod.snd := by simp [List.map_map, Function.comp_def]
        rw [eq,e]
        suffices ∀ {as' bs'}, PairwiseRel (Has (extend as Γ)) as' bs' →
            PairwiseRel (fun A t => Has (extend as Γ) t A) bs' as' from this args
        intro as' bs' a
        induction a with
        | nil => exact .nil
        | cons h _ u => exact .cons h u
      have argsN : PairwiseRel (fun A t => Has (extend as Γ) t A ∧ Normal t)
          (zs.map (fun z => z.2.2)) ts :=
        with_normal args' normal
      apply PairwiseRel.mapAlong argsN
      intro z m u hu
      have slot := slots z m
      have hz := List.mem_reverse.mp (List.mem_of_getElem? slot)
      exact ih hu.2 (links _ (List.mem_append_left _ hz)) sg (loc.child sep perm slot) hu.1

theorem prefix_of_marker (e : eligible 1 t = true)
    (h : ∃ X Y, Shape w (d+1) X Y ∧ Body w Γ t X Y) : PrefixAt w (d+1) 0 t := by
  obtain ⟨s,n⟩ := eligible_iff.mp e
  obtain ⟨X,Y,r,h⟩ := h
  have m : Joint.SameAt (X::Γ) t [X] t := Joint.same_scoped s (by
    intro i l; cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l); rfl)
  apply read_prefix n r _ _ (m.move (meaning_sound h))
  · intro A a
    cases List.mem_singleton.mp a
    exact r.rel.simple
  · refine ⟨rfl,?_⟩
    rintro (_|j) ds k u _
    · rfl
    · simp at u

/- The converse constructs one witness in the width budget. Every
   continuation of an unobserved child is allowed by the top rule. -/
def Uses (w i : Nat) (t : Tm) (x : Link) : Prop :=
  ∀ Γ : List Ty, Γ[i]? = some x.1 → (meaning w t Γ).test x.2

def Built (w d i : Nat) (t : Tm) : Prop :=
  ∀ k, ∃ x : Link, Shape w d x.1 x.2 ∧ Above k x ∧ Uses w i t x

theorem collect_bounded (g : PairwiseRel (Built w d) is ts) (k : Nat) :
    ∃ zs : List (Nat × Link), zs.map Prod.fst = is ∧
      (∀ x ∈ zs.map Prod.snd, Shape w d x.1 x.2 ∧ Above (k+1) x) ∧
      (zs.map Prod.snd).Pairwise Cross ∧
      PairwiseRel (fun z t => Uses w z.1 t z.2) zs ts := by
  induction g generalizing k with
  | nil => exact ⟨[],rfl,by simp,.nil,.nil⟩
  | @cons i t is ts w _ ih =>
    obtain ⟨x,r,a,g⟩ := w (k+1)
    obtain ⟨n,lt,h⟩ := fresh_bound (tagsOf x) k
    obtain ⟨zs,u,b,p,c⟩ := ih n
    refine ⟨(i,x)::zs,congrArg (List.cons i) u,?_,?_,.cons g c⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨r,a⟩
      · exact ⟨(b _ m).1,fun j hj => Nat.le_trans (by omega) ((b _ m).2 j hj)⟩
    · refine List.pairwise_cons.mpr ⟨?_,p⟩
      intro y m j hj hy
      have := (b _ m).2 j hy
      have := h j hj
      omega

theorem assemble (bound : l ≤ w) (g : PairwiseRel (Built w d) is ts)
    (p : is.Perm (List.range l)) (k : Nat) :
    ∃ xs ys : List Link, xs.length = l ∧
      Shape w (d+1) (parent xs ys k).1 (parent xs ys k).2 ∧ Above k (parent xs ys k) ∧
      ∀ Γ, PairwiseRel (fun t => (meaning w t (extend xs Γ)).test) ts (ys.map Prod.snd) := by
  obtain ⟨zs,e,a,c,f⟩ := collect_bounded g k
  obtain ⟨ws,b,ew⟩ := reorder p e
  let xs := (ws.map Prod.snd).reverse
  let ys := zs.map Prod.snd
  have perm : ys.Perm xs := (b.map _).trans (List.reverse_perm _).symm
  have length : xs.length = l := by
    have u := congrArg List.length ew
    simpa [xs] using u
  have rel := fun x m => a x (perm.mem_iff.mpr m)
  have s : Separate k ys := ⟨fun x m hk => Nat.not_succ_le_self k ((a x m).2 _ hk), c⟩
  refine ⟨xs,ys,length,.next (fun x m => (rel x m).1) (s.perm perm) perm (length ▸ bound), ?_, ?_⟩
  · intro j hj
    rcases (parent_tags perm).mp hj with rfl|⟨x,hx,r⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le ((rel _ hx).2 _ r)
  · intro Γ
    have loc : ∀ z ∈ zs, (extend xs Γ)[z.1]? = some z.2.1 := by
      intro z hz
      apply extend_new
      simp only [xs,List.reverse_reverse]
      exact lookup_range ew (b.mem_iff.mp hz)
    change PairwiseRel (fun t => (meaning w t (extend xs Γ)).test) ts ((zs.map Prod.snd).map Prod.snd)
    clear g e a c b perm rel s
    induction f with
    | nil => exact .nil
    | @cons z t zs ts r _ ih =>
      exact .cons (r _ (loc z (by simp))) (ih (fun x m => loc _ (by simp [m])))

theorem wrap {xs : List Link}
    (g : (meaning w u (extend xs Γ)).test (.q k)) :
    (meaning w (lams xs.length u) Γ).test (arrows (xs.map Prod.fst) (.q k)) := by
  induction xs generalizing Γ with
  | nil => exact g
  | cons a as ih =>
    apply ih (Γ := a.1::Γ)
    simpa [extend] using g

private theorem args_ok (h : (meaning w t Γ).out (arrows ds (.q k)))
    (rs : PairwiseRel (fun u => (meaning w u Γ).test) ts ds) :
    (meaning w (apps t ts) Γ).test (.q k) := by
  induction rs generalizing t with
  | nil =>
    cases t with
    | lam => cases h
    | _ => exact fun _ e => List.mem_singleton.mp e ▸ h
  | @cons u D ts ds a _ ih =>
    apply ih (t := app t u)
    exact ⟨D,arrows ds (.q k),h,a,by rw [Deep.chain_parts]; exact List.mem_cons_self⟩

theorem build_prefix (h : PrefixAt w d i t) : Built w d i t := by
  induction d generalizing i t with
  | zero =>
    intro k
    exact ⟨(.top,.top), .zero, by simp [Above,tagsOf,Ty.tags], fun _ _ => meaning_top⟩
  | succ d ih =>
    obtain ⟨l,is,ts,b,p,g,rfl⟩ := h
    intro k
    obtain ⟨xs,ys,len,r,a,f⟩ := assemble b (g.mono (fun _ _ b => ih b)) p k
    refine ⟨_,r,a,?_⟩
    intro Γ v
    unfold branch
    rw [← len]
    apply wrap
    apply args_ok _ (f Γ)
    change arrows (ys.map Prod.snd) (.q k) ∈ lookupParts (extend xs Γ) (i + xs.length)
    exact List.mem_flatMap.mpr ⟨arrows (ys.map Prod.snd) (.q k),
      by simp [extend_old,v,parent],by rw [Deep.chain_parts]; exact List.mem_cons_self⟩

theorem lead_marker_iff (e : eligible 1 t = true) :
    lead w (d+1) t = some 0 ↔ ∃ X Y, Shape w (d+1) X Y ∧ Body w Γ t X Y := by
  rw [lead_iff (Nat.zero_lt_succ _)]
  refine ⟨?_,prefix_of_marker e⟩
  intro g
  obtain ⟨x,r,_,v⟩ := build_prefix g 0
  exact ⟨_,_,r,v (x.1::Γ) rfl⟩

/-- One call with the complete budget suffices for a closed normal
    abstraction. The implementation also tries the small budget first. -/
theorem lead_typing (s : Closed (lam t)) (n : Normal (lam t)) :
    lead (width (lam t) (.p d)) (d+1) t = some 0 ↔ Has [] (lam t) (.p d) := by
  have e : eligible 1 t = true := eligible_iff.mpr ⟨s,n⟩
  rw [lead_marker_iff (Γ := []) e]
  exact ⟨fun h => meaning_sound (t := lam t) (A := .p d) (w := width (lam t) (.p d)) h,
    meaning_complete n⟩

private theorem leaves (p : 0 < d) (js : List Nat) :
    (js.map var).mapM (lead w d) = some js := by
  cases d with
  | zero => cases p
  | succ d =>
    have leaf (j : Nat) : lead w (d+1) (var j) = some j := by
      rw [lead]
      change (if 0 ≤ j ∧ 0 ≤ w ∧ childMatch d 0 (lead w d) [] then some (j-0) else none) = _
      have h : childMatch d 0 (lead w d) [] = true := by
        cases d <;> rfl
      simp [h]
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.map_cons,List.mapM_cons,leaf,ih]; rfl

/-- With only variable children, a repeated index is harmless
    precisely at the first marker (assuming the right length). -/
theorem flat_iff (js : List Nat) (m d w : Nat) :
    lead w (d+1) (branch 0 m (js.map var)) = some 0 ↔
      m ≤ w ∧ (if d = 0 then js.length = m else js.Perm (List.range m)) := by
  rw [lead,unpack_branch,Nat.zero_add]
  have ok : childMatch d m (lead w d) (js.map var) = true ↔
      (if d = 0 then js.length = m else js.Perm (List.range m)) := by
    cases d with
    | zero => simp only [childMatch,if_true,List.length_map,decide_eq_true_eq]
    | succ d =>
      rw [childMatch,if_neg (Nat.succ_ne_zero _),leaves (Nat.zero_lt_succ d),
        if_neg (Nat.succ_ne_zero _)]
      exact indices_iff js _
  dsimp only
  split
  · rename_i h
    exact iff_of_true (by rw [Nat.sub_self]) ⟨h.2.1,ok.mp h.2.2⟩
  · rename_i h
    exact iff_of_false (by intro a; cases a) (fun a => h ⟨Nat.le_refl _,a.1,ok.mpr a.2⟩)

theorem repeated_iff : Has [] (lam (branch 0 2 [var 0,var 0])) (.p d) ↔ d = 0 := by
  rw [← lead_typing (by simp [Closed,branch,lams,apps,Scoped]) (by simp [branch,lams,apps,Normal,Headed])]
  change lead _ (d+1) (branch 0 2 ([0,0].map var)) = some 0 ↔ _
  rw [flat_iff]
  cases d with
  | zero => exact iff_of_true ⟨by decide,rfl⟩ rfl
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero _)]
    exact iff_of_false (fun h => by cases (indices_iff _ _).mpr h.2) (Nat.succ_ne_zero _)

end HP.Matching
