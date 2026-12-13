import HP.Solver

/-! Infer candidate endpoints of a marker link by tracing an older
    variable through a spine of applications. If a route never inspects
    the marker binder we can choose the output as its own partner. -/
namespace HP.Matching
open Decision Constraint Tm

private def diagonal (x : Link) : Link := (x.1,x.1)

private theorem diagonal_tags (x : Link) : tagsOf (diagonal x) ⊆ tagsOf x := by
  intro j h
  exact List.mem_append_left _ ((List.mem_append.mp h).elim id id)

private theorem diagonal_apart (a : Separate k xs) :
    Separate k (xs.map diagonal) := by
  constructor
  · intro y h e
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp h
    exact a.1 x t (diagonal_tags x e)
  · apply List.pairwise_map.mpr
    exact a.2.imp fun t i u v => t i (diagonal_tags _ u) (diagonal_tags _ v)

theorem self_link (r : Shape w d X Y) : Shape w d Y Y := by
  induction d generalizing X Y with
  | zero => cases r; exact .zero
  | succ d ih =>
    cases r with
    | @next xs ys _ i all s _ b =>
      have g := Shape.next (w := w) (d := d) (ys := xs.map diagonal)
       (fun z (a : z ∈ xs.map diagonal) => by
         obtain ⟨x,e,rfl⟩ := List.mem_map.mp a
         exact ih (all x e).symm) (diagonal_apart s) (.refl _) (by simpa using b)
      rw [List.map_map,List.map_map] at g
      exact g

/-- The first side may be immaterial, needed in a nested argument,
    or completely specified by a direct use of the marker binder. -/
inductive Need where
  | free
  | unknown
  | fixed (A : Ty)

abbrev Route := Need × Ty

def refineNeed (u : Need) (t : Tm) (D : Ty) : Need :=
  match parts D with
  | [] => u
  | B::_ =>
    match t with
    | .var 0 => .fixed B
    | .var (_+1) => u
    | _ => match u with
      | .fixed X => .fixed X
      | _ => .unknown

def advance (t : Tm) : Route → List Route
  | (u,.arr X Y) => (parts Y).map (fun C => (refineNeed u t X, C))
  | _ => []

def routes (Γ : List Ty) : Tm → Option (List Route)
  | .var (i+1) => some ((lookupParts Γ i).map fun B => (.free,B))
  | .app f t => (routes Γ f).map fun xs => xs.flatMap (advance t)
  | _ => none

def Good (n : Nat) : Need → Prop
  | .fixed X => Fits n X
  | _ => True

theorem refine_good (a : Good n u) (b : Fits n D) : Good n (refineNeed u t D) := by
  unfold refineNeed
  split
  · exact a
  · rename_i B bs e
    have g : Fits n B := b.part (e.symm ▸ List.mem_cons_self)
    split
    · exact g
    · exact a
    · cases u <;> first | exact a | trivial

theorem routes_good (a : FitsAll n Γ) (e : routes Γ t = some rs) :
    ∀ r ∈ rs, Good n r.1 ∧ Fits n r.2 := by
  induction t generalizing rs with
  | lam => cases e
  | var i =>
    cases i with
    | zero => cases e
    | succ i =>
      cases e
      intro r m
      obtain ⟨Y,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨X,u,f⟩ := List.mem_flatMap.mp h
      exact ⟨trivial,(a X (List.mem_of_getElem? (show Γ[i]? = some X by simpa using u))).part f⟩
  | app f t ih _ =>
    rw [routes] at e
    cases s : routes Γ f with
    | none => rw [s] at e; cases e
    | some l =>
      rw [s] at e; cases e
      intro r m
      obtain ⟨⟨u,T⟩,v,b⟩ := List.mem_flatMap.mp m
      obtain ⟨g,h⟩ := ih s _ v
      cases T with
      | arr D C =>
        obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp b
        exact ⟨refine_good g h.split.1,h.split.2.part hY⟩
      | _ => cases b

def Tracks (ρ : Env) (X : Ty) (P : Ty → Prop) : Need → Prop
  | .free => ∀ Z, P Z
  | .unknown => True
  | .fixed B => val ρ B = X

private theorem empty_parts (a : parts A = []) : (meaning w t Γ).test A := by
  induction A with
  | top => exact meaning_top
  | meet A B ih jh =>
    obtain ⟨e,f⟩ := List.append_eq_nil_iff.mp a
    exact meaning_meet.mpr ⟨ih e,jh f⟩
  | _ => cases a

theorem refine_tracks (c : parts X = [X]) (p : Tracks ρ X P u)
    (a : (meaning w t (X::Γ)).test (val ρ D)) :
    Tracks ρ X (fun Z => P Z ∧ (meaning w t (Z::Γ)).test (val ρ D))
      (refineNeed u t D) := by
  unfold refineNeed
  split
  · rename_i e
    have l : parts (val ρ D) = [] := by rw [val_parts,e]; rfl
    cases u with
    | free => exact fun Z => ⟨p Z,empty_parts l⟩
    | unknown => trivial
    | fixed => exact p
  · rename_i B bs e
    split
    · have h : val ρ B ∈ parts (val ρ D) := by rw [val_parts,e]; exact List.mem_cons_self
      have z := a (val ρ B) h
      change val ρ B ∈ lookupParts (X::Γ) 0 at z
      change val ρ B = X
      simpa [lookupParts,c] using z
    · cases u with
      | free => exact fun Z => ⟨p Z,a⟩
      | unknown => trivial
      | fixed => exact p
    · cases u <;> first | exact p | trivial

theorem routes_trace {ρ : Env} (c : parts X = [X]) (e : routes Γ t = some rs)
    (a : (meaning w t (X::Γ.map (val ρ))).out Y) :
    ∃ r ∈ rs, val ρ r.2 = Y ∧
      Tracks ρ X (fun Z => (meaning w t (Z::Γ.map (val ρ))).out Y) r.1 := by
  induction t generalizing Y rs with
  | lam => cases e
  | var i =>
    cases i with
    | zero => cases e
    | succ i =>
      cases e
      have b : lookupParts (Γ.map (val ρ)) i = (lookupParts Γ i).map (val ρ) := by
        unfold lookupParts
        rw [List.getElem?_map]
        cases Γ[i]? <;> simp [val_parts]
      change Y ∈ lookupParts (Γ.map (val ρ)) i at a
      have z := a
      rw [b] at z
      obtain ⟨T,m,h⟩ := List.mem_map.mp z
      exact ⟨(.free,T),List.mem_map.mpr ⟨T,m,rfl⟩,h,fun _ => a⟩
  | app f t ih _ =>
    rw [routes] at e
    cases s : routes Γ f with
    | none => rw [s] at e; cases e
    | some l =>
      rw [s] at e; cases e
      obtain ⟨D,C,h,v,y⟩ := a
      obtain ⟨⟨u,T⟩,m,b,g⟩ := ih s h
      change val ρ T = .arr D C at b
      cases T with
      | arr A B =>
        cases b
        rw [val_parts] at y
        obtain ⟨U,z,rfl⟩ := List.mem_map.mp y
        refine ⟨(refineNeed u t A,U),List.mem_flatMap.mpr
          ⟨(u,.arr A B),m,List.mem_map.mpr ⟨U,z,rfl⟩⟩,rfl,?_⟩
        have q := refine_tracks (D := A) c g v
        change Tracks ρ X _ (refineNeed u t A) at q
        change Tracks ρ X _ (refineNeed u t A)
        cases j : refineNeed u t A with
        | free =>
          rw [j] at q
          exact fun Z => ⟨_,_,(q Z).1,(q Z).2,by rw [val_parts]; exact List.mem_map.mpr ⟨U,z,rfl⟩⟩
        | unknown => trivial
        | fixed => rw [j] at q; exact q
      | _ => cases b

/-- An unknown route prevents the shortcut. The full search remains
    available in this case, even if some other route was determined. -/
def known : Route → Bool
  | (.unknown,_) => false
  | _ => true

def ends : Route → Link
  | (.fixed X,Y) => (X,Y)
  | (_,Y) => (Y,Y)

def forced (Γ : List Ty) (t : Tm) : Option (List Link) :=
  (routes Γ t).bind fun rs => if rs.all known then some (rs.map ends) else none

theorem forced_ready (a : FitsAll n Γ) (e : forced Γ t = some xs) :
    ∀ x ∈ xs, Ready n x := by
  obtain ⟨rs,m,q⟩ := Option.bind_eq_some_iff.mp e
  split at q
  · cases q
    intro x f
    obtain ⟨⟨u,B⟩,k,rfl⟩ := List.mem_map.mp f
    obtain ⟨d,g⟩ := routes_good a m _ k
    cases u with
    | fixed => exact ⟨d,g⟩
    | _ => exact ⟨g,g⟩
  · cases q

def Body (w : Nat) (Γ : List Ty) (t : Tm) (X Y : Ty) :=
  (meaning w t (X::Γ)).test Y

private theorem to_output (m : routes Γ t = some rs) (c : parts Y = [Y])
    (h : Body w Δ t X Y) : (meaning w t (X::Δ)).out Y := by
  have b : Y ∈ parts Y := by rw [c]; exact List.mem_cons_self
  cases t with
  | lam => cases m
  | _ => exact h Y b

private theorem from_output (m : routes Γ t = some rs) (c : parts Y = [Y])
    (h : (meaning w t (X::Δ)).out Y) : Body w Δ t X Y := by
  have e : ∀ Z ∈ parts Y, (meaning w t (X::Δ)).out Z := by
    intro Z a
    rw [c] at a
    cases List.mem_singleton.mp a
    exact h
  cases t with
  | lam => cases m
  | _ => exact e

theorem forced_iff {ρ : Env} (e : forced Γ t = some xs) :
    (∃ X Y, Shape w (d+1) X Y ∧ Body w (Γ.map (val ρ)) t X Y) ↔
    ∃ x ∈ xs, Shape w (d+1) (val ρ x.1) (val ρ x.2) ∧
      Body w (Γ.map (val ρ)) t (val ρ x.1) (val ρ x.2) := by
  refine ⟨?_,fun ⟨_,_,a,h⟩ => ⟨_,_,a,h⟩⟩
  rintro ⟨X,Y,a,h⟩
  have c : parts X = [X] ∧ parts Y = [Y] := by
    cases a; exact ⟨Deep.chain_parts ..,Deep.chain_parts ..⟩
  obtain ⟨rs,m,q⟩ := Option.bind_eq_some_iff.mp e
  split at q
  · rename_i all
    cases q
    obtain ⟨⟨u,B⟩,k,v,r⟩ := routes_trace (ρ := ρ) c.1 m (to_output m c.2 h)
    have f := List.all_eq_true.mp all _ k
    refine ⟨ends (u,B),List.mem_map.mpr ⟨_,k,rfl⟩,?_⟩
    change val ρ B = Y at v
    cases u with
    | unknown => cases f
    | free =>
      change Shape w (d+1) (val ρ B) (val ρ B) ∧ Body _ _ _ (val ρ B) (val ρ B)
      rw [v]
      exact ⟨self_link a,from_output m c.2 (r Y)⟩
    | fixed A =>
      change val ρ A = X at r
      change Shape w (d+1) (val ρ A) (val ρ B) ∧ Body _ _ _ (val ρ A) (val ρ B)
      rw [r,v]
      exact ⟨a,h⟩
  · cases q

end HP.Matching
