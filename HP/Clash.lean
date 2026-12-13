import HP.RowTest

/-! On an old link of level at least two, a new marker binder
    would force the terminal tag into a separated domain. -/
namespace HP.Deep
open Tm Ty Decision Fixed

private theorem clash_simple_part {A B : Ty} (s : Simple A) (h : B ∈ parts A) :
    A = B := by
  rcases s with rfl | ⟨ds,k,rfl⟩
  · cases h
  · rw [chain_parts] at h
    exact (List.mem_singleton.mp h).symm

private theorem clash_rel_left_shape {n : Nat} {X Y : Ty} (r : Rel (n+1) X Y) :
    ∃ (xs ys : List Link) (k : Nat), X = arrows (ys.map Prod.snd) (.q k) ∧
      Y = arrows (xs.map Prod.fst) (.q k) ∧
      (∀ x ∈ xs, Rel n x.1 x.2) ∧ Separate k xs ∧ ys.Perm xs := by
  cases r with
  | @next xs ys d k rel sep perm =>
    exact ⟨xs,ys,k,rfl,rfl,rel,sep,perm⟩

private theorem clash_rel_right_shape {n : Nat} {X Y : Ty} (r : Rel (n+1) X Y) :
    ∃ (xs : List Link) (k : Nat), Y = arrows (xs.map Prod.fst) (.q k) := by
  cases r with
  | @next xs ys d k rel sep perm =>
    exact ⟨xs,k,rfl⟩

private theorem clash_pair_at {R : α → β → Prop} {S : β → γ → Prop}
    (c : PairwiseRel R xs ts) (p : PairwiseRel S ts us) (e : a ∈ xs) :
    ∃ t u, R a t ∧ S t u ∧ u ∈ us := by
  induction c generalizing us with
  | nil => cases e
  | @cons x t xs ts r c ih =>
    cases us with
    | nil => cases p
    | cons u us =>
      cases p with
      | cons s p =>
        rcases List.mem_cons.mp e with rfl|e
        · exact ⟨t,u,r,s,List.mem_cons_self⟩
        · obtain ⟨v,z,a,b,m⟩ := ih p e
          exact ⟨v,z,a,b,List.mem_cons_of_mem _ m⟩

private theorem clash_neutral_component (v : Γ[i]? = some X) (sx : Simple X)
    (h : Has Γ (apps (var i) ts) A) (e : C ∈ parts A) :
    ∃ ds, X = arrows ds C ∧ PairwiseRel (Has Γ) ts ds := by
  induction ts using snocInd generalizing A C with
  | nil =>
    change Has Γ (var i) A at h
    rcases origins h e with ⟨_,D,z,w,p⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    cases Option.some.inj (v.symm.trans w)
    have q := clash_simple_part sx p
    exact ⟨[],by simpa using q,.nil⟩
  | snoc ts t ih =>
    rw [apps_single] at h
    rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,D,E,z,hf,ha,p⟩|⟨_,z⟩ <;> cases z
    obtain ⟨ds,q,c⟩ := ih (C := .arr D E) hf (by simp [parts])
    have sx' : Simple (arrows ds (.arr D E)) := q ▸ sx
    have sde : Simple (.arr D E) := Simple.tail sx'
    have se : Simple E := by
      exact Simple.tail (xs := [D]) (A := E)
        (by simpa only [arrows_cons,arrows_nil] using sde)
    have eq : E = C := clash_simple_part se p
    refine ⟨ds ++ [D],?_,c.snoc ha⟩
    rw [arrows_append,q,eq]
    rfl

private theorem clash_peel_lams {m : Nat}
    (h : Has Γ (lams m t) (arrows ds (.q k))) :
    ∃ Δ es, ds = Δ.reverse ++ es ∧ Δ.length = m ∧
      Has (Δ ++ Γ) t (arrows es (.q k)) := by
  obtain ⟨pre,post,rfl,len,g⟩ := peel_lams m k h
  exact ⟨pre.reverse,post,by simp,by simp [len],g⟩

private theorem clash_tree_chain (v : Γ[i]? = some X) (sx : Simple X)
    (a : TreeAt w h i t) (g : Has Γ t (arrows ds (.q k))) :
    ∃ us, X = arrows us (.q k) := by
  induction h generalizing Γ i t ds k with
  | zero =>
    change t = var i at a
    subst t
    have g' : Has Γ (apps (var i) []) (arrows ds (.q k)) := by
      simpa [apps] using g
    obtain ⟨us,q,_⟩ := clash_neutral_component v sx (ts := []) g' (show
      arrows ds (.q k) ∈ parts (arrows ds (.q k)) from by
      rw [chain_parts]
      simp)
    refine ⟨us ++ ds,?_⟩
    rw [← arrows_append] at q
    exact q
  | succ h ih =>
    obtain ⟨m,xs,us,le,perm,c,rfl⟩ := a
    obtain ⟨Δ,es,q,l,p⟩ := clash_peel_lams g
    have v' : (Δ ++ Γ)[i+m]? = some X := by
      rw [List.getElem?_append_right (by omega),show i+m-Δ.length=i by omega]
      exact v
    obtain ⟨vs,z,_⟩ := clash_neutral_component v' sx p (show
      arrows es (.q k) ∈ parts (arrows es (.q k)) from by
      rw [chain_parts]
      simp)
    refine ⟨vs ++ es,?_⟩
    rw [← arrows_append] at z
    exact z

theorem clash (v : Γ[i]? = some X) (r : Rel (d+2) X Y)
    (c : PairwiseRel (TreeAt w h) js ts) (e : m ∈ js)
    (g : Has Γ (branch i (m+1) ts) (.p j)) : False := by
  obtain ⟨ox,oy,k,hx,hy,old_rel,old_sep,old_perm⟩ := clash_rel_left_shape r
  unfold branch at g
  rw [show i+(m+1)=i+1+m by omega] at g
  obtain ⟨A,B,pr,hb⟩ := has_lam_p g
  obtain ⟨mx,my,l,ha,hb',_,_,_⟩ := clash_rel_left_shape pr
  rw [ha,hb'] at hb
  obtain ⟨Δ,es,split,len,hneutral⟩ := clash_peel_lams hb
  rw [← ha] at hneutral
  have v' : (Δ ++ A::Γ)[i+m+1]? = some X := by
    rw [List.getElem?_append_right (by omega),show i+m+1-Δ.length=i+1 by omega]
    simpa using v
  have sx : Simple X := r.simple
  have hneutral' : Has (Δ ++ A::Γ) (apps (var (i+m+1)) ts) (arrows es (.q l)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hneutral
  obtain ⟨us,hX,pus⟩ := clash_neutral_component v' sx hneutral' (show
      arrows es (.q l) ∈ parts (arrows es (.q l)) from by
    rw [chain_parts]
    simp)
  have hX' : X = arrows (us ++ es) (.q l) := by
    rw [hX,arrows_append]
  obtain ⟨old_eq,tag_eq⟩ := arrows_inj (hx.symm.trans hX')
  obtain ⟨u,D,hu,hd,Dmem⟩ := clash_pair_at c pus e
  have old_mem : D ∈ oy.map Prod.snd := by
    rw [old_eq]
    exact List.mem_append_left _ Dmem
  obtain ⟨x,xmem,rfl⟩ := List.mem_map.mp old_mem
  have xmem' : x ∈ ox := old_perm.mem_iff.mp xmem
  have no_old : k ∉ x.snd.tags := by
    intro q
    apply old_sep.1 x xmem'
    exact List.mem_append_right _ q
  obtain ⟨ds,ell,shape⟩ := clash_rel_right_shape (old_rel x xmem')
  have slot : (Δ ++ A::Γ)[m]? = some A := by
    rw [List.getElem?_append_right (by omega), len, Nat.sub_self]
    rfl
  have sa : Simple A := by
    rw [ha]
    exact .inr ⟨_,_,rfl⟩
  obtain ⟨zs,az⟩ := clash_tree_chain slot sa hu (shape ▸ hd)
  have tags : l = ell := (arrows_inj (ha.symm.trans az)).2
  have kd : k ∈ x.snd.tags := by
    rw [shape,← tags,← tag_eq]
    exact result_mem _ _
  exact no_old kd

end HP.Deep
