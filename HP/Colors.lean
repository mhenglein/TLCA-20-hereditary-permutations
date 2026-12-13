import HP.Spine

namespace HP
open Ty

theorem tags_arrows {xs : List Ty} :
    j ∈ (arrows xs (.q k)).tags ↔ j = k ∨ ∃ a ∈ xs, j ∈ a.tags := by
  induction xs with
  | nil => simp [Ty.tags]
  | cons a xs ih =>
    simp only [arrows_cons, Ty.tags, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h|e|⟨x,m,g⟩)
      · exact .inr ⟨a,.inl rfl,h⟩
      · exact .inl e
      · exact .inr ⟨x,.inr m,g⟩
    · rintro (e|⟨x,rfl|m,g⟩)
      · exact .inr (.inl e)
      · exact .inl g
      · exact .inr (.inr ⟨x,m,g⟩)

theorem result_mem (xs : List Ty) (k : Nat) : k ∈ (arrows xs (.q k)).tags :=
  tags_arrows.mpr (.inl rfl)

theorem Rel.simple (r : Rel d a b) : Simple a := by
  cases r with
  | zero => exact .inl rfl
  | next => exact .inr ⟨_,_,rfl⟩

theorem Rel.zero_eq (r : Rel 0 a b) : a = .top ∧ b = .top := by
  cases r; exact ⟨rfl,rfl⟩

theorem Rel.snd_tag (r : Rel (d+1) a b) : ∃ k, k ∈ b.tags := by
  cases r; exact ⟨_,result_mem _ _⟩

def Cross (x y : Link) : Prop := ∀ j ∈ tagsOf x, j ∉ tagsOf y

theorem Cross.symm (h : Cross x y) : Cross y x := fun j a b => h j b a

theorem Separate.perm {xs ys : List Link} (s : Separate k xs) (p : xs.Perm ys) :
    Separate k ys :=
  ⟨fun _ hx => s.1 _ (p.mem_iff.mpr hx), s.2.perm p (fun h => Cross.symm h)⟩

theorem Separate.overlap {xs : List Link} {x y : Link} (s : Separate k xs)
    (a : x ∈ xs) (b : y ∈ xs) (hx : j ∈ tagsOf x) (hy : j ∈ tagsOf y) : x = y := by
  have p : xs.Pairwise (fun x y => x = y ∨ Cross x y) := s.2.imp (fun h => .inr h)
  have q : xs.Pairwise (flip (fun x y => x = y ∨ Cross x y)) :=
    p.imp (fun h => h.elim (fun e => .inl e.symm) (fun e => .inr e.symm))
  exact (List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) p q a b).resolve_right
    (fun h => h j hx hy)

/-- Unused arrow suffixes on both sides come from the same links, even
    when the term abstracts fewer variables than the type allows. -/
theorem Separate.align {xs ys zs : List Link} (s : Separate k xs)
    (r : ∀ x ∈ xs, Rel d x.1 x.2)
    (u : ∀ x ∈ ys, x ∈ xs) (v : ∀ z ∈ zs, z ∈ xs)
    (e : ys.map Prod.snd = zs.map Prod.fst) : ys = zs := by
  induction ys generalizing zs with
  | nil => simpa using e.symm
  | cons y ys ih =>
    cases zs with
    | nil => cases e
    | cons z zs =>
      obtain ⟨eq,es⟩ := List.cons.inj e
      have a := u y (by simp)
      have b := v z (by simp)
      have hyz : y = z := by
        cases d with
        | zero =>
          obtain ⟨a1,a2⟩ := (r y a).zero_eq
          obtain ⟨b1,b2⟩ := (r z b).zero_eq
          exact Prod.ext (a1.trans b1.symm) (a2.trans b2.symm)
        | succ d =>
          obtain ⟨j,h⟩ := (r y a).snd_tag
          exact s.overlap a b (List.mem_append_right _ h)
            (List.mem_append_left _ (show j ∈ z.1.tags by rw [← eq]; exact h))
      rw [hyz, ih (fun x h => u x (by simp [h])) (fun x h => v x (by simp [h])) es]

theorem active_perm {as bs cs ds : List Link}
    (p : (as ++ bs).Perm (cs ++ ds)) (s : Separate k (cs ++ ds))
    (r : ∀ x ∈ cs ++ ds, Rel d x.1 x.2) (e : bs.map Prod.snd = ds.map Prod.fst) :
    as.Perm cs := by
  have h := s.align r (fun _ a => p.mem_iff.mp (List.mem_append_right as a))
    (fun _ a => List.mem_append_right cs a) e
  rw [h] at p
  exact (List.perm_append_right_iff ds).mp p

def parent (xs ys : List Link) (k : Nat) : Link :=
  (arrows (ys.map Prod.snd) (.q k), arrows (xs.map Prod.fst) (.q k))

theorem parent_tags {xs ys : List Link} (p : ys.Perm xs) :
    j ∈ tagsOf (parent xs ys k) ↔ j = k ∨ ∃ x ∈ xs, j ∈ tagsOf x := by
  simp only [parent,tagsOf, List.mem_append,tags_arrows,List.mem_map]
  constructor
  · rintro ((h|⟨_,⟨x,m,rfl⟩,a⟩)|(h|⟨_,⟨x,m,rfl⟩,a⟩))
    · exact .inl h
    · exact .inr ⟨x,p.mem_iff.mp m,.inr a⟩
    · exact .inl h
    · exact .inr ⟨x,m,.inl a⟩
  · rintro (h|⟨x,m,a|a⟩)
    · exact .inl (.inl h)
    · exact .inr (.inr ⟨_,⟨x,m,rfl⟩,a⟩)
    · exact .inl (.inr ⟨_,⟨x,p.mem_iff.mpr m,rfl⟩,a⟩)

def extend (as : List Link) (Γ : List Ty) := as.reverse.map Prod.fst ++ Γ

theorem extend_simple (g : SimpleCtx Γ) {as : List Link} (r : ∀ x ∈ as, Rel d x.1 x.2) :
    SimpleCtx (extend as Γ) := by
  intro A h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    exact (r _ (List.mem_reverse.mp m)).simple
  · exact g _ h

theorem extend_old : (extend as Γ)[i + as.length]? = Γ[i]? := by
  unfold extend
  rw [List.getElem?_append_right (by simp)]
  simp

theorem extend_new {i : Nat} {x : Link} {as : List Link} (h : as.reverse[i]? = some x) :
    (extend as Γ)[i]? = some x.1 := by
  obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp h
  unfold extend
  rw [List.getElem?_append_left (by simpa using b), List.getElem?_map, h]; rfl

/-- Only slot i can return a result tag belonging to link x. -/
structure Isolated (Γ : List Ty) (i : Nat) (x : Link) : Prop where
  atSlot : Γ[i]? = some x.1
  only : ∀ {j ds k}, Γ[j]? = some (arrows ds (.q k)) → k ∈ tagsOf x → j = i

theorem Isolated.outer {as bs ys : List Link}
    (h : Isolated Γ i (parent (as ++ bs) ys k))
    (s : Separate k (as ++ bs)) (p : ys.Perm (as ++ bs))
    (v : (extend as Γ)[j]? = some (arrows ds (.q k))) : j = i + as.length := by
  unfold extend at v
  by_cases lt : j < (as.reverse.map Prod.fst).length
  · rw [List.getElem?_append_left lt] at v
    obtain ⟨x,m,e⟩ := List.mem_map.mp (List.mem_of_getElem? v)
    apply (s.1 x (List.mem_append_left _ (List.mem_reverse.mp m)) ?_).elim
    exact List.mem_append_left _ (show k ∈ x.1.tags by rw [e]; exact result_mem _ _)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at v
    have eq := h.only v ((parent_tags p).mpr (.inl rfl))
    simp only [List.length_map, List.length_reverse] at lt eq
    omega

theorem Separate.different {i j : Nat} {x y : Link} {as : List Link} (s : Separate k as) (a : as[i]? = some x)
    (b : as[j]? = some y) (f : m ∈ tagsOf x) (g : m ∈ tagsOf y) : i = j := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
  have r := List.pairwise_iff_getElem.mp s.2
  by_cases l : i < j
  · exact (r i j hi hj l m f g).elim
  by_cases l' : j < i
  · exact (r j i hj hi l' m g f).elim
  omega

theorem Isolated.child {as bs ys : List Link}
    (h : Isolated Γ i (parent (as ++ bs) ys k))
    (s : Separate k (as ++ bs)) (p : ys.Perm (as ++ bs))
    (v : as.reverse[j]? = some x) : Isolated (extend as Γ) j x := by
  have mem := List.mem_append_left bs (List.mem_reverse.mp (List.mem_of_getElem? v))
  refine ⟨extend_new v, ?_⟩
  intro l ds m w f
  unfold extend at w
  by_cases lt : l < (as.reverse.map Prod.fst).length
  · rw [List.getElem?_append_left lt, List.getElem?_map] at w
    cases e : as.reverse[l]? with
    | none => simp [e] at w
    | some y =>
      rw [e, Option.map_some] at w
      have a : Separate k as := ⟨fun _ u => s.1 _ (List.mem_append_left _ u),
        (List.pairwise_append.mp s.2).1⟩
      refine (a.perm (List.reverse_perm _).symm).different e v ?_ f
      apply List.mem_append_left
      rw [Option.some.inj w]
      exact result_mem _ _
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at w
    have eq := h.only w ((parent_tags p).mpr (.inr ⟨_,mem,f⟩))
    rw [eq, h.atSlot] at w
    have tag := (arrows_inj (Option.some.inj w)).2
    exact (s.1 _ mem (tag.symm ▸ f)).elim

end HP
