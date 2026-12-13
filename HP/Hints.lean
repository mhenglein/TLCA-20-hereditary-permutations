import HP.HeadGuard

/-! Before introducing symbols, read the possible residual type shapes
    from an old neutral head. A new or unknown head imposes no such hint. -/
namespace HP.Constraint
open Decision Fixed Tm

def codomains : Ty → List Ty
  | .arr _ B => parts B
  | _ => []

def traceHead (Γ : List Ty) (l : Nat) : Tm → Option (List Ty)
  | .var i => if i < l then none else some (lookupParts Γ (i-l))
  | .app f _ => (traceHead Γ l f).map (fun xs => xs.flatMap codomains)
  | .lam _ => none

theorem trace_ok {Γ Δ : List Ty} {ρ : Env}
    (e : traceHead Γ Δ.length t = some xs)
    (h : Has (Δ ++ Γ.map (val ρ)) t A) (a : B ∈ parts A) :
    ∃ X ∈ xs, val ρ X = B := by
  induction t generalizing xs A B with
  | var i =>
    rw [traceHead] at e
    split at e
    · cases e
    rename_i l
    cases e
    rcases origins h a with ⟨_,D,j,q,g⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> first | cases j | cases z
    rw [List.getElem?_append_right (Nat.le_of_not_lt l),List.getElem?_map] at q
    cases u : Γ[i-Δ.length]? with
    | none => simp [u] at q
    | some T =>
      simp only [u,Option.map_some,Option.some.injEq] at q
      subst D
      rw [val_parts] at g
      obtain ⟨X,c,rfl⟩ := List.mem_map.mp g
      exact ⟨X,List.mem_flatMap.mpr ⟨T,by simp [u],c⟩,rfl⟩
  | app f t ih _ =>
    rw [traceHead] at e
    cases u : traceHead Γ Δ.length f with
    | none => simp [u] at e
    | some fs =>
      rw [u,Option.map_some] at e
      cases e
      rcases origins h a with ⟨_,_,z,_⟩|⟨_,_,D,C,z,hf,_,g⟩|⟨_,z⟩ <;> cases z
      obtain ⟨F,c,v⟩ := ih u hf List.mem_cons_self
      cases F with
      | arr X Y =>
        cases v
        rw [val_parts] at g
        obtain ⟨Z,j,rfl⟩ := List.mem_map.mp g
        exact ⟨Z,List.mem_flatMap.mpr ⟨_,c,j⟩,rfl⟩
      | _ => cases v
  | lam => cases e

def suffixes (w : Nat) (Γ : List Ty) (l : Nat) (t : Tm) :=
  match traceHead Γ l t with
  | none => blank w
  | some xs => xs.flatMap skeleton

def hints (w : Nat) (Γ : List Ty) : Nat → Tm → List Pattern
  | l, .lam t => (hints w Γ (l+1) t).map (List.cons none)
  | l, t => suffixes w Γ l t

theorem suffix_ok {Γ Δ : List Ty} {ρ : Env} {xs : List Link} (b : xs.length ≤ w)
    (h : Has (Δ ++ Γ.map (val ρ)) t (arrows (xs.map Prod.fst) (.q i))) :
    ∃ ps ∈ suffixes w Γ Δ.length t, Align ps xs := by
  unfold suffixes
  split
  · exact blank_ok xs b
  rename_i fs e
  have self : arrows (xs.map Prod.fst) (.q i) ∈ parts (arrows (xs.map Prod.fst) (.q i)) := by
    cases xs <;> exact List.mem_cons_self
  obtain ⟨A,m,u⟩ := trace_ok e h self
  obtain ⟨ps,c,z⟩ := (skeleton_ok A xs i).mpr (by rw [← u,erase_val])
  exact ⟨ps,List.mem_flatMap.mpr ⟨_,m,c⟩,z⟩

theorem hint_ok {Γ Δ : List Ty} {ρ : Env} {xs : List Link} (b : xs.length ≤ w)
    (h : Has (Δ ++ Γ.map (val ρ)) t (arrows (xs.map Prod.fst) (.q i))) :
    ∃ ps ∈ hints w Γ Δ.length t, Align ps xs := by
  induction t generalizing xs Δ with
  | var | app => exact suffix_ok b h
  | lam t ih =>
    cases xs with
    | nil => exact (has_lam_q h).elim
    | cons x xs =>
      rw [List.map_cons,arrows_cons] at h
      obtain ⟨ps,c,z⟩ := ih (Δ := x.1::Δ) (xs := xs)
        (Nat.le_trans (Nat.le_succ _) b) (has_lam_arr h)
      exact ⟨none::ps,List.mem_map.mpr ⟨_,c,rfl⟩,.cons trivial z⟩

def plans (w : Nat) (Γ : List Ty) (t : Tm) :=
  if allowed 0 t then hints w Γ 1 t else []

def witness (w d : Nat) (Γ : List Ty) (t : Tm) :=
  select w (generate w d) (plans w Γ t)

theorem admits_typed {Γ : List Ty} {ρ : Env} (r : Shape w (d+1) X Y)
    (h : Has (X::Γ.map (val ρ)) t Y) :
    Admits (plans w Γ t) Y := by
  rw [plans,if_pos (allowed_of_typed r h)]
  cases r with
  | @next xs ys _ i _ _ _ b =>
    exact (admits_iff xs).mpr (hint_ok (Δ := [_]) (Γ := Γ) (ρ := ρ) b h)

end HP.Constraint
