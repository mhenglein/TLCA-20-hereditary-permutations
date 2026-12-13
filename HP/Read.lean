import HP.Colors
import HP.Full
import HP.Meta
import HP.WeakNormalization

namespace HP
open Tm Ty

theorem subject_wh (w : WH t u) (h : Has Γ t A) : Has Γ u A := by
  induction w with
  | refl => exact h
  | step a _ ih => exact ih (beta_forward a.beta_step h)

/-- Expose one lambda at a time. No head normalization assumption is required. -/
theorem has_head_q (h : Has Γ t (arrows xs (.q k))) : ∃ l i ts, Head t l i ts := by
  induction xs generalizing t Γ with
  | nil =>
    rcases Semantics.exposes_q h with ⟨_,w⟩|⟨i,ts,w⟩
    · exact (has_lam_q (subject_wh w h)).elim
    · exact ⟨_,_,_,.neu w⟩
  | cons a xs ih =>
    rcases Semantics.exposes_q h with ⟨_,w⟩|⟨i,ts,w⟩
    · obtain ⟨_,_,_,g⟩ := ih (has_lam_arr (subject_wh w h))
      exact ⟨_,_,_,.lam w g⟩
    · exact ⟨_,_,_,.neu w⟩

theorem Head.strip (a : Head t l j ts) {xs : List Link}
    (g : Has Γ t (arrows (xs.map Prod.fst) (.q k))) :
    ∃ as bs : List Link, xs = as ++ bs ∧ as.length = l ∧
      Has (extend as Γ) (apps (.var j) ts) (arrows (bs.map Prod.fst) (.q k)) := by
  induction a generalizing xs Γ with
  | neu w => exact ⟨[],xs,rfl,rfl,subject_wh w g⟩
  | lam w _ ih =>
    cases xs with
    | nil => exact (has_lam_q (subject_wh w g)).elim
    | cons x xs =>
      obtain ⟨as,bs,e,len,v⟩ := ih (has_lam_arr (subject_wh w g))
      refine ⟨x::as,bs,congrArg (List.cons _) e,congrArg Nat.succ len,?_⟩
      simpa [extend] using v

theorem read_link (r : Rel d a b) (g : SimpleCtx Γ)
    (loc : Isolated Γ i (a,b)) (h : Has Γ t b) : PS d i t := by
  induction d generalizing Γ i t a b with
  | zero => trivial
  | succ d ih =>
    cases r with
    | @next xs ys _ k rel sep perm =>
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
      refine ⟨_,_,head,_,p,?_⟩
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
      apply PairwiseRel.mapAlong args'
      intro z m u hu
      have slot := slots z m
      have hz := List.mem_reverse.mp (List.mem_of_getElem? slot)
      exact ih (rel _ (List.mem_append_left _ hz)) sg (loc.child sep perm slot) hu

theorem soundness (h : Has [] t (.p d)) : Test (d+1) t := by
  rcases Semantics.exposes_p h with ⟨b,w⟩|⟨i,ts,w⟩
  · obtain ⟨a,c,r,g⟩ := has_lam_p (subject_wh w h)
    refine ⟨b,w,read_link r ?_ ?_ g⟩
    · intro A m
      simp at m
      subst A
      exact r.simple
    · refine ⟨rfl,?_⟩
      rintro (_|j) ds k e _
      · rfl
      · simp at e
  · exact (no_spine_p (subject_wh w h)).elim

end HP
