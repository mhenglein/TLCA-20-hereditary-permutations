import HP.Pattern

/-! Enumerate only compatible structures. Every generated node contributes
    one fresh symbol shared by the two ends. No tag alphabet is traversed. -/
namespace HP.Constraint
open Decision

def join (i : Nat) (xs ys : List Link) : Link :=
  (arrows (ys.map Prod.snd) (.q i), arrows (xs.map Prod.fst) (.q i))

theorem pair_join (ρ : Env) (i : Nat) (xs ys : List Link) :
    pair ρ (join i xs ys) = join (ρ i) (xs.map (pair ρ)) (ys.map (pair ρ)) := by
  unfold pair join
  rw [val_chain,val_chain,List.map_map,List.map_map,List.map_map,List.map_map]
  rfl

theorem ready_join (h : i < n) {xs ys : List Link} (b : ∀ x ∈ xs, Ready n x)
    (p : ys.Perm xs) : Ready n (join i xs ys) := by
  constructor
  · apply fits_chain h
    intro A e
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp e
    exact (b x (p.mem_iff.mp u)).2
  · apply fits_chain h
    intro A e
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp e
    exact (b x u).1

/-- Stop at the first successful order instead of constructing the
    factorial-size permutation list. -/
def permute : Nat → List Link → Pick (List Link)
  | 0, _, k => k []
  | n+1, xs, k => anyOf xs.eraseDups fun x =>
      permute n (xs.erase x) fun ys => k (x::ys)

theorem permute_eq (n : Nat) (xs : List Link) (k : List Link → Job) :
    permute n xs k = anyOf (orders n xs) k := by
  induction n generalizing xs k with
  | zero =>
    funext m s
    simp [permute,orders,anyOf]
  | succ n ih =>
    rw [permute,orders]
    funext m s
    apply Bool.eq_iff_iff.mpr
    simp only [ih,anyOf,List.any_eq_true,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨x,e,ys,t,h⟩
      exact ⟨_,⟨x,e,ys,t,rfl⟩,h⟩
    · rintro ⟨zs,⟨x,e,ys,t,rfl⟩,h⟩
      exact ⟨x,e,ys,t,h⟩

def arrange (i : Nat) (xs : List Link) : Pick Link :=
  fun k => apart i xs (permute xs.length xs fun ys => k (join i xs ys))

def Ordered (i : Nat) (xs : List Link) (q : Link → Prop) :=
  Separate i xs ∧ ∃ ys, ys.Perm xs ∧ q (join i xs ys)

theorem arrange_spec {xs : List Link} {k : Link → Job} {q : Link → Env → Prop}
    (g : ∀ x, Stable n (q x))
    (u : ∀ x, Ready n x → Spec n (k x) (fun ρ => q (pair ρ x) ρ))
    (a : i < n) (b : ∀ x ∈ xs, Ready n x) :
    Spec n (arrange i xs k) (fun ρ => Ordered (ρ i) (xs.map (pair ρ)) (fun x => q x ρ)) := by
  let R := fun ρ : Env => ∃ ys, ys.Perm (xs.map (pair ρ)) ∧ q (join (ρ i) (xs.map (pair ρ)) ys) ρ
  have r : Stable n R := by
    intro ρ σ h
    unfold R
    rw [h i a,agree_list h b]
    exact exists_congr fun _ => and_congr Iff.rfl (g _ _ _ h)
  rw [arrange,permute_eq]
  apply apart_ok a b _ R r
  have t (ys) (e : ys ∈ orders xs.length xs) :=
    u _ (ready_join a b ((orders_iff rfl).mp e))
  apply (any_spec t).change
  intro ρ
  constructor
  · rintro ⟨ys,m,h⟩
    rw [pair_join] at h
    exact ⟨_,((orders_iff rfl).mp m).map _,h⟩
  · rintro ⟨ys,h,v⟩
    obtain ⟨zs,p,rfl⟩ := reorder h.symm rfl
    exact ⟨zs,(orders_iff rfl).mpr p.symm,by rw [pair_join]; exact v⟩

def block (gen : Hint → Pick Link) (ps : Pattern) : Pick Link :=
  fun k => fresh fun i => collect gen ps fun xs => arrange i xs k

theorem block_spec {gen : Hint → Pick Link}
    (ih : ∀ z, Produces (gen z) (Conforms w d z))
    (ps : Pattern) (n : Nat) (k : Link → Job) (q : Link → Env → Prop)
    (g : ∀ x, Stable n (q x))
    (e : ∀ m, n ≤ m → ∀ x, Ready m x → Spec m (k x) (fun ρ => q (pair ρ x) ρ)) :
    Spec n (block gen ps k) (fun ρ => ∃ i xs, FamilyOf w d ps xs ∧
      Ordered i xs (fun x => q x ρ)) := by
  unfold block
  let P := fun i ρ => ∃ xs, FamilyOf w d ps xs ∧ Ordered i xs (fun x => q x ρ)
  apply fresh_spec (p := P)
  · intro i ρ σ h
    exact exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (exists_congr fun ys => and_congr Iff.rfl (g (join i xs ys) _ _ h)))
  intro i l
  have t := Nat.le_trans l (Nat.le_succ i)
  apply collect_spec ih ps (i+1) _ (fun xs ρ => Ordered (ρ i) xs (fun x => q x ρ))
  · intro xs ρ σ h
    dsimp only [Ordered]
    rw [h i (Nat.lt_succ_self i)]
    exact and_congr Iff.rfl (exists_congr fun ys => and_congr Iff.rfl (g _ _ _ (h.down t)))
  intro m h xs b
  have r := Nat.le_trans t h
  exact arrange_spec (fun x => (g x).up r) (e m r) h b

def select (w : Nat) (gen : Hint → Pick Link) (pss : List Pattern) : Pick Link :=
  fun k => anyOf pss fun ps => if ps.length ≤ w then block gen ps k else reject

def Admits (pss : List Pattern) (Y : Ty) :=
  ∃ (xs : List Link) (i : Nat), Y = arrows (xs.map Prod.fst) (.q i) ∧ ∃ ps ∈ pss, Align ps xs

theorem align_ext {xs ys : List Link} (e : xs.map Prod.fst = ys.map Prod.fst)
    (a : Align ps xs) : Align ps ys := by
  induction a generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => cases e
  | cons h _ ih =>
    cases ys with
    | nil => cases e
    | cons y ys =>
      obtain ⟨q,r⟩ := List.cons.inj e
      exact .cons (q ▸ h) (ih r)

theorem admits_iff (xs : List Link) :
    Admits pss (arrows (xs.map Prod.fst) (.q i)) ↔ ∃ ps ∈ pss, Align ps xs := by
  constructor
  · rintro ⟨ys,j,e,ps,h,a⟩
    have l := (arrows_inj e).1
    exact ⟨_,h,align_ext l.symm a⟩
  · exact fun h => ⟨_,_,rfl,h⟩

theorem select_spec {gen : Hint → Pick Link} (ih : ∀ z, Produces (gen z) (Conforms w d z))
    (pss : List Pattern) :
    Produces (select w gen pss) (fun x => Shape w (d+1) x.1 x.2 ∧ Admits pss x.2) := by
  intro n k q g e
  let P := fun ps ρ => List.length ps ≤ w ∧ ∃ i xs,
    FamilyOf w d ps xs ∧ Ordered i xs (fun x => q x ρ)
  have a (ps : Pattern) (_ : ps ∈ pss) :
      Spec n (if ps.length ≤ w then block gen ps k else reject) (P ps) := by
    split
    · rename_i l
      exact (block_spec ih ps n k q g e).change fun _ => (and_iff_right l).symm
    · rename_i l
      exact impossible fun _ e => l e.1
  apply (any_spec a).change
  intro ρ
  constructor
  · rintro ⟨ps,h,l,i,xs,⟨t,r⟩,s,ys,u,v⟩
    have len : xs.length ≤ w := r.length_eq ▸ l
    exact ⟨join i xs ys,⟨.next t s u len,⟨xs,i,rfl,ps,h,r⟩⟩,v⟩
  · rintro ⟨⟨X,Y⟩,⟨t,h⟩,v⟩
    change Shape w (d+1) X Y at t
    cases t with
    | @next xs ys _ i a s p l =>
      obtain ⟨ps,b,r⟩ := (admits_iff xs).mp h
      exact ⟨ps,b,r.length_eq.symm ▸ l,i,xs,⟨a,r⟩,s,ys,p,v⟩

def generate (w : Nat) : Nat → Hint → Pick Link
  | 0, z => fun k => if z = none ∨ z = some .top then k (.top,.top) else reject
  | d+1, z => select w (generate w d) (layouts w z)

theorem generate_spec (w d : Nat) (z : Hint) :
    Produces (generate w d z) (Conforms w d z) := by
  induction d generalizing z with
  | zero =>
    intro n k q g h
    have a : Matches z .top ↔ z = none ∨ z = some .top := by
      cases z with
      | none => simp [Matches]
      | some A => cases A <;> simp [Matches,erase,val]
    have b (ρ : Env) : (∃ x, Conforms w 0 z x ∧ q x ρ) ↔
        Matches z .top ∧ q (.top,.top) ρ := by
      constructor
      · rintro ⟨⟨X,Y⟩,⟨t,u⟩,v⟩
        change Shape w 0 X Y at t
        cases t; exact ⟨u,v⟩
      · exact fun ⟨u,v⟩ => ⟨_,⟨Shape.zero,u⟩,v⟩
    rw [generate]
    split
    · rename_i l
      refine (h n (Nat.le_refl _) (.top,.top) (by simp [Ready,Fits,Ty.tags])).change ?_
      intro ρ; rw [b]; exact (and_iff_right (a.mpr l)).symm
    · rename_i l
      exact impossible fun ρ e => l (a.mp ((b ρ).mp e).1)
  | succ d ih =>
    intro n k q g h
    apply (select_spec ih (layouts w z) n k q g h).change
    intro ρ
    apply exists_congr
    rintro ⟨X,Y⟩
    apply and_congr_left
    intro _
    unfold Conforms
    apply and_congr_right
    intro a
    change Shape w (d+1) X Y at a
    cases a with
    | @next xs ys _ i _ _ _ l => exact (admits_iff xs).trans (layouts_ok z l i)

end HP.Constraint
