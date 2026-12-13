import HP.Colors
import HP.Expansion

namespace HP
open Tm Ty

def Above (k : Nat) (x : Link) : Prop := ∀ j ∈ tagsOf x, k ≤ j

/-- Each witness works in every context with the specified variable assignment. -/
def Realizes (i : Nat) (t : Tm) (x : Link) : Prop :=
  ∀ Γ : List Ty, Γ[i]? = some x.1 → Has Γ t x.2

def Witness (d i : Nat) (t : Tm) : Prop :=
  ∀ k, ∃ x : Link, Rel d x.1 x.2 ∧ Above k x ∧ Realizes i t x

theorem fresh_bound (xs : List Nat) (k : Nat) :
    ∃ n, k < n ∧ ∀ i ∈ xs, i < n := by
  induction xs generalizing k with
  | nil => exact ⟨k+1,Nat.lt_succ_self _,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,lt,h⟩ := ih (max k x)
    refine ⟨n,by omega,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · omega
    · exact h _ m

theorem collect_links (g : PairwiseRel (Witness d) is ts) (k : Nat) :
    ∃ zs : List (Nat × Link), zs.map Prod.fst = is ∧
      (∀ x ∈ zs.map Prod.snd, Rel d x.1 x.2 ∧ Above (k+1) x) ∧
      (zs.map Prod.snd).Pairwise Cross ∧
      PairwiseRel (fun z t => Realizes z.1 t z.2) zs ts := by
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

theorem build_links (g : PairwiseRel (Witness d) is ts)
    (p : is.Perm (List.range l)) (k : Nat) :
    ∃ xs ys : List Link, xs.length = l ∧
      Rel (d+1) (parent xs ys k).1 (parent xs ys k).2 ∧ Above k (parent xs ys k) ∧
      ∀ Γ, PairwiseRel (Has (extend xs Γ)) ts (ys.map Prod.snd) := by
  obtain ⟨zs,e,a,c,f⟩ := collect_links g k
  obtain ⟨ws,b,ew⟩ := reorder p e
  let xs := (ws.map Prod.snd).reverse
  let ys := zs.map Prod.snd
  have perm : ys.Perm xs := (b.map _).trans (List.reverse_perm _).symm
  have length : xs.length = l := by
    have u := congrArg List.length ew
    simpa [xs] using u
  have rel := fun x m => a x (perm.mem_iff.mpr m)
  have s : Separate k ys := ⟨fun x m hk => Nat.not_succ_le_self k ((a x m).2 _ hk), c⟩
  refine ⟨xs,ys,length,.next (fun x m => (rel x m).1) (s.perm perm) perm, ?_, ?_⟩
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
    change PairwiseRel (Has (extend xs Γ)) ts ((zs.map Prod.snd).map Prod.snd)
    clear g e a c b perm rel s
    induction f with
    | nil => exact .nil
    | @cons z t zs ts r _ ih =>
      exact .cons (r _ (loc z (by simp))) (ih (fun x m => loc _ (by simp [m])))

theorem wrap_lams {xs : List Link}
    (g : Has (extend xs Γ) u (.q k)) :
    Has Γ (lams xs.length u) (arrows (xs.map Prod.fst) (.q k)) := by
  induction xs generalizing Γ with
  | nil => exact g
  | cons a as ih =>
    apply Has.lam
    apply ih
    simpa [extend] using g

theorem Scheme.realize (h : Scheme d i t) : Witness d i t := by
  induction d generalizing i t with
  | zero =>
    intro k
    exact ⟨(.top,.top), .zero, by simp [Above,tagsOf,Ty.tags], fun _ _ => .top⟩
  | succ d ih =>
    obtain ⟨l,ts,head,is,p,g⟩ := h
    intro k
    obtain ⟨xs,ys,len,r,a,f⟩ := build_links (g.mono (fun _ _ b => ih b)) p k
    refine ⟨_,r,a,?_⟩
    intro Γ v
    apply head.typed.mpr
    rw [← len]
    apply wrap_lams
    apply use_args _ (f Γ)
    apply Has.var
    rw [extend_old]; exact v

theorem completeness (h : FullTest (d+1) t) : Has [] t (.p d) := by
  obtain ⟨b,w,p⟩ := h
  obtain ⟨x,r,_,g⟩ := Scheme.realize p 0
  exact w.typed.mpr (.perm r (g _ rfl))

end HP
