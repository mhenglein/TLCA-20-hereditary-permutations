import HP.EdgeMatch

/-! An order of evaluated occurrences lifts to the symbolic inputs
    even when several names have the same value. -/
namespace HP.Matching
open Constraint

private theorem lift_links {xs ys : List Ty} {as : List Link} {ρ : Env}
    (hx : as.map Prod.fst = xs.map (val ρ)) (hy : as.map Prod.snd = ys.map (val ρ)) :
    ∃ zs : List Link, zs.map Prod.fst = xs ∧ zs.map Prod.snd = ys ∧
      zs.map (pair ρ) = as := by
  induction as generalizing xs ys with
  | nil =>
    have x : xs = [] := by simpa using hx.symm
    have y : ys = [] := by simpa using hy.symm
    exact ⟨[],x.symm,y.symm,rfl⟩
  | cons a as ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
        obtain ⟨l,p⟩ := List.cons.inj hx
        obtain ⟨r,q⟩ := List.cons.inj hy
        obtain ⟨zs,e,f,g⟩ := ih p q
        have u : pair ρ (x,y) = a := Prod.ext l.symm r.symm
        exact ⟨(x,y)::zs,congrArg (List.cons x) e,congrArg (List.cons y) f,
          by rw [List.map_cons,u,g]⟩

theorem lift_iff {xs ys : List Ty} {ρ : Env} (len : xs.length ≤ w) :
    Shape w (d+1) (arrows (xs.map (val ρ)) (.q (ρ k))) (arrows (ys.map (val ρ)) (.q (ρ l))) ↔
      ρ k = ρ l ∧ ∃ zs : List Link, zs.map Prod.fst = xs ∧ (zs.map Prod.snd).Perm ys ∧
        Separate (ρ k) (zs.map (pair ρ)) ∧
        ∀ z ∈ zs, Shape w d (val ρ z.1) (val ρ z.2) := by
  constructor
  · intro s
    generalize hx : arrows (xs.map (val ρ)) (.q (ρ k)) = A at s
    generalize hy : arrows (ys.map (val ρ)) (.q (ρ l)) = B at s
    cases s.symm with
    | @next as bs _ j rel sep perm _ =>
      obtain ⟨x,ex⟩ := arrows_inj hx
      obtain ⟨y,ey⟩ := arrows_inj hy
      have p : (ys.map (val ρ)).Perm (as.map Prod.snd) := by rw [y]; exact perm.map _
      obtain ⟨us,g,z⟩ := reorder p rfl
      obtain ⟨zs,a,b,e⟩ := lift_links x.symm z.symm
      refine ⟨ex.trans ey.symm,zs,a,by rw [b]; exact g.symm,by rw [ex,e]; exact sep,?_⟩
      intro u m
      apply rel (pair ρ u)
      rw [← e]
      exact List.mem_map.mpr ⟨u,m,rfl⟩
  · rintro ⟨v,zs,a,p,sep,r⟩
    have x : (zs.map (pair ρ)).map Prod.fst = xs.map (val ρ) := by
      rw [← a,List.map_map,List.map_map]; rfl
    have y : ((zs.map (pair ρ)).map Prod.snd).Perm (ys.map (val ρ)) := by
      have h := p.map (val ρ)
      rw [List.map_map] at h ⊢
      exact h
    obtain ⟨us,g,z⟩ := reorder y rfl
    have m : (zs.map (pair ρ)).length ≤ w := by
      rw [List.length_map]
      simpa only [← a,List.length_map] using len
    rw [← x,← z,← v]
    apply Shape.symm
    apply Shape.next _ sep g.symm m
    intro q u
    obtain ⟨t,f,rfl⟩ := List.mem_map.mp u
    exact r t f

open Edge

private theorem has_chain (h : Shape w (d+1) (val ρ X) Y) : chain X ≠ none := by
  intro e
  have f : chain (val ρ X) = none := by
    clear h
    induction X with
    | arr U V _ ih =>
      rw [chain] at e
      rw [val,chain,ih (by split at e <;> first | assumption | cases e)]
    | q => cases e
    | _ => rfl
  generalize g : val ρ X = Z at f h
  cases h
  rw [chain_arrows] at f
  cases f

/-- Without fixed names the edge solver works with arbitrary continuations. -/
def connect := Edge.connectWith 0

theorem connect_under (a : Fits n X) (b : Fits n Y) :
    Under bnd n (connectWith bnd w d X Y) (fun ρ => Shape w d (val ρ X) (val ρ Y)) := by
  induction d generalizing X Y with
  | zero =>
    have top : Fits n .top := by simp [Fits,Ty.tags]
    rw [connectWith]
    apply under_of
    apply ((unify_ok a top).both (unify_ok b top) ?_).change
    · intro ρ
      dsimp only [val]
      constructor
      · rintro ⟨x,y⟩; rw [x,y]; exact .zero
      · intro s
        generalize val ρ X = U at *
        generalize val ρ Y = V at *
        cases s
        exact ⟨rfl,rfl⟩
    · intro ρ σ e; dsimp only [val]; rw [agree_val e b]
  | succ d ih =>
    have fail (p : ∀ ρ, ¬Shape w (d+1) (val ρ X) (val ρ Y)) :
        Under bnd n (fun _ => reject) (fun ρ => Shape w (d+1) (val ρ X) (val ρ Y)) :=
      under_of <| no.change fun ρ => (iff_false_intro (p ρ)).symm
    rw [connectWith]
    cases ex : chain X with
    | none => exact fail (fun _ h => has_chain h ex)
    | some u =>
      rcases u with ⟨xs,k⟩
      cases ey : chain Y with
      | none => exact fail (fun _ h => has_chain h.symm ey)
      | some v =>
        rcases v with ⟨ys,l⟩
        dsimp only
        split
        case isFalse bad => exact fail (fun _ h => bad (shape_chain_data h ex ey).2.1)
        rename_i len
        split
        case isFalse bad => exact fail (fun _ h => bad (shape_chain_data h ex ey).2.2)
        split
        case isFalse bad => exact fail (fun _ h => bad (shape_chain_data h ex ey).1)
        obtain ⟨hx,g⟩ := chain_fits a ex
        obtain ⟨hy,f⟩ := chain_fits b ey
        have u : Fits n (.q k) := by simpa [Fits,Ty.tags] using g
        have v : Fits n (.q l) := by simpa [Fits,Ty.tags] using f
        have t : Under bnd n (Edge.matchAt bnd (connectWith bnd w d) k xs ys []) (Matched w d k xs ys []) :=
          fun cont Q h z fix => matchAt_spec _ (fun _ _ => ih) g xs ys [] hx hy
            (by simp) Q h cont z fix
        apply ((under_of (unify_ok u v)).both t (matched_stable g hx hy (by simp))).change
        intro ρ _
        dsimp only [val]
        rw [chain_sound ex,chain_sound ey,val_chain,val_chain,lift_iff len]
        simp only [Ty.q.injEq,Matched,List.reverse_nil,List.nil_append]

theorem connect_ok (a : Fits n X) (b : Fits n Y) :
    Checks n (connect w d X Y) (fun ρ => Shape w d (val ρ X) (val ρ Y)) :=
  fun k Q h z => connect_under (bnd := 0) a b k Q h z (fun _ _ _ l => (Nat.not_lt_zero _ l).elim)

end HP.Matching
