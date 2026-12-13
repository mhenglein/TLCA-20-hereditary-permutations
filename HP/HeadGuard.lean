import HP.Generate

/-! A necessary condition independent of any choice of witness.
    Among the new binders only the marker's own variable can supply
    its result tag. At this binder the application count is forced. -/
namespace HP.Constraint
open Decision Fixed Tm

def balance (l a : Nat) : Tm → Bool
  | .var i => decide (l < i ∨ (i = l ∧ a = l))
  | .app t _ => balance l (a+1) t
  | .lam _ => true

def allowed (l : Nat) : Tm → Bool
  | .lam t => allowed (l+1) t
  | t => balance l 0 t

def Local (Γ : List Ty) (l r k : Nat) : Prop :=
  ∀ i, i ≤ l → ∀ X, Γ[i]? = some X → k ∈ X.tags →
    i = l ∧ ∃ ds, X = arrows ds (.q k) ∧ ds.length = r

theorem component_tags (a : B ∈ parts A) : B.tags ⊆ A.tags := by
  induction A with
  | top => cases a
  | meet X Y ih jh =>
    rcases List.mem_append.mp a with h|h
    · exact fun _ e => List.mem_append_left _ (ih h e)
    · exact fun _ e => List.mem_append_right _ (jh h e)
  | _ => cases List.mem_singleton.mp a; exact List.Subset.refl _

theorem single (a : C ∈ parts (arrows ds (.q k))) : C = arrows ds (.q k) := by
  cases ds <;> exact List.mem_singleton.mp a

theorem balance_aux (g : Local Γ l r k)
    (h : Has Γ t A) (a : B ∈ parts A) (b : k ∈ B.tags)
    (u : balance l m t ≠ true) :
    ∃ ds, B = arrows ds (.q k) ∧ ds.length + l ≠ r + m := by
  induction t generalizing A B m with
  | var i =>
    rcases origins h a with ⟨_,D,z,v,e⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    rw [balance,ne_eq,decide_eq_true_eq] at u
    obtain ⟨rfl,ds,rfl,len⟩ := g i (Nat.le_of_not_gt fun t => u (.inl t)) D v (component_tags e b)
    exact ⟨_,single e,fun r => u (.inr ⟨rfl,(Nat.add_left_cancel (len ▸ r)).symm⟩)⟩
  | app t s ih _ =>
    rcases origins h a with ⟨_,_,z,_⟩|⟨_,_,D,E,z,f,_,e⟩|⟨_,z⟩ <;> cases z
    obtain ⟨ds,q,z⟩ := ih (m := m+1) (B := .arr D E) f List.mem_cons_self
      (List.mem_append_right _ (component_tags e b)) u
    cases ds with
    | nil => cases q
    | cons x xs =>
      rw [arrows_cons] at q
      cases q
      rw [List.length_cons,Nat.succ_add, Nat.add_succ] at z
      exact ⟨_,single e,fun h => z (congrArg Nat.succ h)⟩
  | lam => exact (u rfl).elim

theorem balance_ok (g : Local Γ l r k)
    (h : Has Γ t (arrows ds (.q k))) (a : ds.length + l = r) :
    balance l 0 t = true := by
  by_cases u : balance l 0 t = true
  · exact u
  obtain ⟨es,q,b⟩ := balance_aux g h (B := arrows ds (.q k))
    (by cases ds <;> exact List.mem_cons_self) (result_mem _ _) u
  cases (arrows_inj q).1
  exact (b a).elim

theorem allowed_chain (g : Local Γ l r k) (h : Has Γ t (arrows ds (.q k)))
    (a : ds.length + l = r) (s : ∀ X ∈ ds, k ∉ X.tags) :
    allowed l t = true := by
  induction t generalizing Γ ds l with
  | app | var => exact balance_ok g h a
  | lam t ih =>
    cases ds with
    | nil => exact (has_lam_q h).elim
    | cons X ds =>
      rw [List.length_cons] at a
      apply ih (Γ := X::Γ) (ds := ds) _ (has_lam_arr h) (by omega)
        (fun _ m => s _ (List.mem_cons_of_mem _ m))
      intro i u B v e
      cases i with
      | zero =>
        cases Option.some.inj v
        exact (s _ List.mem_cons_self e).elim
      | succ i =>
        obtain ⟨rfl,b⟩ := g i (Nat.le_of_succ_le_succ u) _ v e
        exact ⟨rfl,b⟩

theorem allowed_of_typed (r : Shape w (d+1) X Y)
    (h : Has (X::Γ) t Y) : allowed 0 t = true := by
  cases r with
  | @next xs ys _ k _ s p _ =>
    apply allowed_chain (r := xs.length) _ h (by simp)
    · intro Z e
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp e
      exact fun a => s.1 x m (List.mem_append_left _ a)
    intro i u B v _
    cases Nat.eq_zero_of_le_zero u
    cases Option.some.inj v
    exact ⟨rfl,_,rfl,by simp [p.length_eq]⟩

end HP.Constraint
