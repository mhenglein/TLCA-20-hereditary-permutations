import HP.FixedDecision

/-! Explicit bounds at every judgment, including applications and projections. -/
namespace HP.Fixed
open Ty Tm Decision Coverage

theorem chain_bound (a : k < K) (h : ∀ T ∈ xs, bound T ≤ K) :
    bound (arrows xs (.q k)) ≤ K := by
  induction xs with
  | nil => exact a
  | cons x xs ih =>
    rw [arrows_cons,bound]
    exact Nat.max_le.mpr ⟨h _ List.mem_cons_self,
      ih fun _ e => h _ (List.mem_cons_of_mem _ e)⟩

theorem Short.names (r : Short w K d X Y) : bound X ≤ K ∧ bound Y ≤ K := by
  induction r with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | next _ _ p _ lt ih =>
    constructor
    · apply chain_bound lt
      intro T e
      obtain ⟨x,v,rfl⟩ := List.mem_map.mp e
      exact (ih _ (p.mem_iff.mp v)).2
    · apply chain_bound lt
      intro T e
      obtain ⟨x,v,rfl⟩ := List.mem_map.mp e
      exact (ih _ v).1

/-- Bound the rank, span, intersection breadth and tag alphabet. -/
def Within (A : Ty) (w : Nat) (X : Ty) : Prop :=
  rank X ≤ rank A ∧ span X ≤ max (span A) ((rank A - 1)*w) ∧
  breadth X ≤ breadth A ∧ bound X ≤ bound A + w

theorem self_within (A : Ty) (w : Nat) : Within A w A :=
  ⟨Nat.le_refl _,Nat.le_max_left ..,Nat.le_refl _,Nat.le_add_right ..⟩

theorem Within.arrow (h : Within A w (.arr X Y)) : Within A w X ∧ Within A w Y := by
  obtain ⟨r,s,b,k⟩ := h
  rw [rank] at r
  rw [span] at s
  rw [breadth] at b
  rw [bound] at k
  obtain ⟨r₁,r₂⟩ := Nat.max_le.mp r
  obtain ⟨s₁,s₂⟩ := Nat.max_le.mp (Nat.le_of_succ_le s)
  obtain ⟨b₁,b₂⟩ := Nat.max_le.mp b
  obtain ⟨k₁,k₂⟩ := Nat.max_le.mp k
  exact ⟨⟨Nat.le_of_succ_le r₁,s₁,b₁,k₁⟩,r₂,s₂,b₂,k₂⟩

theorem Within.pair (h : Within A w (.meet X Y)) : Within A w X ∧ Within A w Y := by
  obtain ⟨r,s,b,k⟩ := h
  rw [rank] at r
  rw [span] at s
  rw [breadth] at b
  rw [bound] at k
  obtain ⟨r₁,r₂⟩ := Nat.max_le.mp r
  obtain ⟨s₁,s₂⟩ := Nat.max_le.mp s
  obtain ⟨k₁,k₂⟩ := Nat.max_le.mp k
  exact ⟨⟨r₁,s₁,Nat.le_trans (Nat.le_add_right ..) b,k₁⟩,
    r₂,s₂,Nat.le_trans (Nat.le_add_left ..) b,k₂⟩

theorem Within.link (h : Within A w (.p d)) (r : Short w (bound A + w) (d+1) X Y) :
    Within A w X ∧ Within A w Y := by
  have rk := link_rank r.rel
  have br := breadth_link r.rel
  have pos := breadth_pos A
  have len := r.depth
  have tg := r.names
  have le : d+1 ≤ rank A - 1 := by
    have u := h.1
    rw [rank] at u
    omega
  have l := Nat.le_trans (Nat.mul_le_mul_right w le) (Nat.le_max_right (span A) _)
  have k : d+1 ≤ rank A := Nat.le_trans le (Nat.sub_le ..)
  exact ⟨⟨Nat.le_trans rk.1 k,Nat.le_trans len.1 l,br.1.symm ▸ pos,tg.1⟩,
    Nat.le_trans rk.2 k,Nat.le_trans len.2 l,br.2.symm ▸ pos,tg.2⟩

/-- A derivation records the bound every time a new type enters.
    Elimination can only take a subtype of a preceding judgment. -/
inductive Small (A : Ty) (w : Nat) : List Ty → Tm → Ty → Prop where
  | var : Within A w B → Γ[i]? = some B → Small A w Γ (.var i) B
  | lam : Within A w (.arr X Y) → Small A w (X::Γ) t Y → Small A w Γ (.lam t) (.arr X Y)
  | app : Small A w Γ f (.arr X Y) → Small A w Γ t X → Small A w Γ (.app f t) Y
  | intro : Within A w (.meet X Y) → Small A w Γ t X → Small A w Γ t Y →
      Small A w Γ t (.meet X Y)
  | fst : Small A w Γ t (.meet X Y) → Small A w Γ t X
  | snd : Small A w Γ t (.meet X Y) → Small A w Γ t Y
  | top : Small A w Γ t .top
  | perm : Within A w (.p d) → Short w (bound A + w) (d+1) X Y →
      Small A w (X::Γ) t Y → Small A w Γ (.lam t) (.p d)

theorem Small.within (h : Small A w Γ t X) : Within A w X := by
  induction h with
  | var a | lam a | intro a | perm a => exact a
  | app _ _ ih _ => exact ih.arrow.2
  | fst _ ih => exact ih.pair.1
  | snd _ ih => exact ih.pair.2
  | top => exact ⟨Nat.zero_le _,Nat.zero_le _,breadth_pos _,Nat.zero_le _⟩

theorem Small.typed (h : Small A w Γ t X) : Has Γ t X := by
  induction h with
  | var _ e => exact .var e
  | lam _ _ ih => exact .lam ih
  | app _ _ ih jh => exact .app ih jh
  | intro _ _ _ ih jh => exact .intro ih jh
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | top => exact .top
  | perm _ r _ ih => exact .perm r.rel ih

theorem Small.part (h : Small A w Γ t X) (m : Y ∈ parts X) : Small A w Γ t Y := by
  induction X with
  | top => cases m
  | meet X Y ih jh =>
    rcases List.mem_append.mp m with e|e
    · exact ih (.fst h) e
    · exact jh (.snd h) e
  | _ => cases List.mem_singleton.mp m; exact h

theorem make_small (s : Within A w X) (h : ∀ Y ∈ parts X, Small A w Γ t Y) :
    Small A w Γ t X := by
  induction X with
  | top => exact .top
  | meet X Y ih jh =>
    exact .intro s (ih s.pair.1 fun _ e => h _ (List.mem_append_left _ e))
      (jh s.pair.2 fun _ e => h _ (List.mem_append_right _ e))
  | _ => exact h _ List.mem_cons_self

theorem small_offer (h : ∀ X ∈ xs, Small A w Γ t X) (s : Within A w B)
    (e : supply xs B = true) : Small A w Γ t B :=
  make_small s fun _ m => h _ (List.contains_iff_mem.mp (List.all_eq_true.mp e _ m))

theorem run_small (t : Tm) (g : ∀ X ∈ Γ, Within A w X) :
    (∀ X ∈ (run (links w (bound A + w)) t Γ).out, Small A w Γ t X) ∧
    (∀ X, Within A w X → (run (links w (bound A + w)) t Γ).test X = true →
      Small A w Γ t X) := by
  induction t generalizing Γ with
  | var i =>
    have a : ∀ X ∈ lookupParts Γ i, Small A w Γ (var i) X := by
      intro X h
      obtain ⟨Y,m,z⟩ := List.mem_flatMap.mp h
      have v : Γ[i]? = some Y := by simpa using m
      exact Small.part (.var (g _ (List.mem_of_getElem? v)) v) z
    exact ⟨a,fun _ s => small_offer a s⟩
  | app f u ih jh =>
    have a : ∀ X ∈ (run (links w (bound A + w)) (app f u) Γ).out, Small A w Γ (app f u) X := by
      intro X h
      obtain ⟨B,D,m,e,k⟩ := consume_mem.mp h
      have d := (ih g).1 _ m
      exact Small.part (.app d ((jh g).2 B d.within.arrow.1 e)) k
    exact ⟨a,fun _ s => small_offer a s⟩
  | lam t ih =>
    have push {X} (a : Within A w X) : ∀ Y ∈ X::Γ, Within A w Y := by
      intro Y m
      rcases List.mem_cons.mp m with rfl|m
      · exact a
      exact g _ m
    refine ⟨by simp [run],?_⟩
    intro X s
    let L := links w (bound A + w)
    change introTest (gate L Γ t) (fun B => (run L t (B::Γ)).test) X = true → _
    induction X with
    | top => exact fun _ => .top
    | q => intro e; cases e
    | arr X Y => exact fun e => .lam s ((ih (push s.arrow.1)).2 _ s.arrow.2 e)
    | meet X Y u v =>
      intro e
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp e
      exact .intro s (u s.pair.1 x) (v s.pair.2 y)
    | p d =>
      intro e
      rw [introTest,List.any_eq_true] at e
      obtain ⟨⟨X,Y⟩,m,h⟩ := e
      have r := links_short (gate_subset m)
      obtain ⟨l,k⟩ := s.link r
      exact .perm s r ((ih (push l)).2 _ k h)

/-- Every successful normal judgment has a proof with these explicit
    bounds at every node. No bound on arbitrary proofs is asserted. -/
theorem intermediate_iff (n : Normal t) :
    Has [] t A ↔ Small A (width t A) [] t A := by
  refine ⟨fun h => ?_,Small.typed⟩
  exact (run_small t (Γ := []) (by simp)).2 A (self_within _ _)
    (complete (valid_links _ _) (fun r => links_iff.mpr r) n h)

end HP.Fixed
