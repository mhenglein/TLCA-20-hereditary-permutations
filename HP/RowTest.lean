import HP.Rebase

/-! Exact tests for a row declaration at an exposed branch.

    The first marker may stop part way through the row. A deeper marker
    must consume the whole row. Its linked domains cannot be hidden in the
    residual target. -/
namespace HP.Deep
open Tm Ty Decision

theorem spend_row (ts : List Tm) (h : Has Γ f (row k (ts.length + r))) :
    Has Γ (apps f ts) (row k r) := by
  induction ts generalizing f r with
  | nil => simpa [apps] using h
  | cons a ts ih =>
    change Has Γ (apps (app f a) ts) (row k r)
    apply ih (f := app f a)
    have h' : Has Γ f (.arr .top (row k (ts.length + r))) := by
      simpa [row, List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    exact .app h' .top

private theorem row_parts (k n : Nat) : parts (row k n) = [row k n] := by
  cases n <;> rfl

theorem chain_parts (ds : List Ty) (k : Nat) :
    parts (arrows ds (.q k)) = [arrows ds (.q k)] := by
  cases ds <;> rfl

private theorem lookup_shift (pre : List Ty) (len : pre.length = m)
    (v : Γ[i]? = some X) :
    (pre.reverse ++ Γ)[i + m]? = some X := by
  have hlen : pre.reverse.length = m := by
    simpa only [List.length_reverse] using len
  rw [List.getElem?_append_right (by omega), hlen]
  simpa using v

private theorem wrap_lams (ds : List Ty)
    (h : Has (ds.reverse ++ Γ) u A) :
    Has Γ (lams ds.length u) (arrows ds A) := by
  induction ds generalizing Γ with
  | nil => simpa [lams] using h
  | cons D ds ih =>
    apply Has.lam
    apply ih (Γ := D :: Γ)
    simpa [List.reverse_cons, List.append_assoc] using h

private theorem fit_domains (ds : List Ty)
    (v : Γ[i]? = some (row k ts.length)) :
    Has Γ (lams ds.length (apps (var (i+ds.length)) ts))
      (arrows ds (.q k)) := by
  have hv := lookup_shift (pre := ds) (m := ds.length)
    (i := i) (X := row k ts.length) (by rfl) v
  have h := spend_row ts (k := k) (r := 0) (.var hv)
  apply wrap_lams ds
  simpa [row, arrows] using h

theorem fit_row (m : Nat) (h : Γ[j]? = some (row k (ts.length + r))) :
    Has Γ (lams m (apps (var (j+m)) ts)) (row k (m+r)) := by
  induction m generalizing Γ j r with
  | zero =>
    rw [Nat.zero_add]
    exact spend_row ts (.var h)
  | succ m ih =>
    rw [Nat.succ_add, row, lams, show j+(m+1)=j+1+m by omega]
    apply Has.lam
    apply ih (Γ := .top :: Γ) (j := j+1)
    simpa using h

theorem row_component (v : Γ[i]? = some (row k r))
    (h : Has Γ (apps (var i) ts) A) (e : C ∈ parts A) :
    ∃ n, ts.length + n = r ∧ C = row k n := by
  generalize he : apps (var i) ts = t at h
  induction h generalizing ts C with
  | var hv =>
    induction ts using snocInd with
    | nil =>
      change var i = var _ at he
      obtain ⟨rfl, rfl⟩ := Tm.var.inj he
      have eq := Option.some.inj (v.symm.trans hv)
      cases eq
      rw [row_parts] at e
      exact ⟨r, by simp, List.mem_singleton.mp e⟩
    | snoc ts a ih =>
      rw [apps_single] at he
      cases he
  | app hf ha ihf iha =>
    induction ts using snocInd with
    | nil => cases he
    | snoc ts a ih =>
      rw [apps_single] at he
      obtain ⟨hprefix, harg⟩ := Tm.app.inj he
      cases hprefix
      cases harg
      obtain ⟨n, hn, en⟩ := ihf (v := v) (C := .arr _ _)
        List.mem_cons_self rfl
      cases n with
      | zero => cases en
      | succ n =>
        cases en
        rw [row_parts] at e
        have ec : C = row k n := List.mem_singleton.mp e
        subst C
        refine ⟨n, ?_, rfl⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢
        omega
  | intro h₁ h₂ ih₁ ih₂ =>
    simp only [parts, List.mem_append] at e
    rcases e with e | e
    · exact ih₁ (v := v) e he
    · exact ih₂ (v := v) e he
  | fst h ih => exact ih (v := v) (C := C) (by simp [parts, e]) he
  | snd h ih => exact ih (v := v) (C := C) (by simp [parts, e]) he
  | top => cases e
  | lam | perm => cases (neu_stop _ _).2 _ he

theorem peel_lams (m : Nat) (q : Nat)
    (h : Has Γ (lams m u) (arrows ds (.q q))) :
    ∃ pre post, ds = pre ++ post ∧ pre.length = m ∧
      Has (pre.reverse ++ Γ) u (arrows post (.q q)) := by
  induction m generalizing Γ ds with
  | zero => exact ⟨[], ds, by simp, rfl, h⟩
  | succ m ih =>
    cases ds with
    | nil => exact (has_lam_q h).elim
    | cons D ds =>
      obtain ⟨pre, post, eq, len, body⟩ :=
        ih (Γ := D :: Γ) (ds := ds) (has_lam_arr h)
      refine ⟨D :: pre, post, ?_, ?_, ?_⟩
      · simp [eq, List.cons_append]
      · simp [len]
      · simpa [List.reverse_cons, List.append_assoc] using body

theorem row_chain (k n : Nat) :
    row k n = arrows (List.replicate n (.top : Ty)) (.q k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row,ih,List.replicate_succ,arrows_cons]

private theorem q_rel (d k : Nat) : Rel (d+1) (.q k) (.q k) := by
  apply Rel.next (xs := []) (ys := [])
  · simp
  · simp [Separate]
  · exact .refl _

/-- A direct proof keeps the range argument constructive. -/
theorem distinct_range (m : Nat) : (List.range m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [List.range_succ,List.Nodup,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    cases List.mem_singleton.mp hb
    exact Nat.ne_of_lt (List.mem_range.mp ha)

private theorem deep_rel (hd : 1 ≤ d) (m k : Nat) :
    Rel (d+1)
      (arrows ((List.range m).map (fun z => .q (k+1+z))) (.q k))
      (arrows ((List.range m).map (fun z => .q (k+1+z))) (.q k)) := by
  let xs : List Link := (List.range m).map (fun z => (.q (k+1+z), .q (k+1+z)))
  have rr : Rel (d+1) (arrows (xs.map Prod.snd) (.q k))
      (arrows (xs.map Prod.fst) (.q k)) := by
    apply Rel.next (xs := xs) (ys := xs)
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      simpa only [Nat.sub_add_cancel hd] using q_rel (d-1) (k+1+z)
    · constructor
      · intro x hx htag
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        simp [tagsOf, Ty.tags] at htag
        omega
      · have aux : ∀ zs : List Nat, zs.Nodup →
            List.Pairwise (fun a b =>
              ∀ q, q ∈ tagsOf (Ty.q (k+1+a), Ty.q (k+1+a)) →
                q ∉ tagsOf (Ty.q (k+1+b), Ty.q (k+1+b))) zs := by
          intro zs nd
          induction zs with
          | nil => exact .nil
          | cons z zs ih =>
            have nd' := List.nodup_cons.mp nd
            apply List.pairwise_cons.mpr
            refine ⟨?_, ih nd'.2⟩
            intro y hy q hq
            have zne : z ≠ y := fun e => nd'.1 (e ▸ hy)
            simp [tagsOf, Ty.tags] at hq
            rw [hq]
            simp [tagsOf, Ty.tags]
            intro eq
            apply zne
            omega
        apply List.pairwise_map.mpr
        exact aux _ (distinct_range _)
    · exact .refl _
  simpa [xs, List.map_map, Function.comp_def] using rr

private theorem linked_fst_ne_top {d : Nat} {x : Link} (h : Rel (d+1) x.1 x.2) :
    x.1 ≠ .top := by
  exact (Fixed.linked_heads h).2.2.1

private theorem rel_domains_ne_top (h : Rel (d+2) X Y) :
    ∃ ds k, Y = arrows ds (.q k) ∧ ∀ D ∈ ds, D ≠ .top := by
  cases h with
  | @next xs ys d k links sep perm =>
    refine ⟨xs.map Prod.fst, k, rfl, ?_⟩
    intro D e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp e
    exact linked_fst_ne_top (links x hx)

theorem row_marker (v : Γ[i]? = some (row k r)) :
    Has Γ (branch i (m+1) ts) (.p j) ↔
      ts.length ≤ r ∧ (j = 0 ∨ ts.length = r) := by
  constructor
  · intro h
    unfold branch at h
    rw [show i+(m+1)=i+1+m by omega] at h
    obtain ⟨A,B,rel,hb⟩ := has_lam_p h
    cases j with
    | zero =>
      have q := first_bound (j := i) (m := m) (ts := ts)
        (X := row k r) v rel hb
      rw [row_span] at q
      exact ⟨q, Or.inl rfl⟩
    | succ j =>
      obtain ⟨ds,k',eqB,non_top⟩ := rel_domains_ne_top rel
      rw [eqB] at hb
      obtain ⟨pre,post,split,lenpre,hneutral⟩ := peel_lams m k' hb
      have v' : (pre.reverse ++ A :: Γ)[i+1+m]? = some (row k r) := by
        have hlen : pre.reverse.length = m := by
          simpa only [List.length_reverse] using lenpre
        rw [List.getElem?_append_right (by omega), hlen]
        have hi : i+1+m-m = i+1 := by omega
        rw [hi]
        simpa using v
      obtain ⟨n,hn,eqC⟩ := row_component v' hneutral (by
        rw [chain_parts]
        exact List.mem_cons_self)
      have post_non_top : ∀ D ∈ post, D ≠ .top := by
        intro D hd
        apply non_top D
        rw [split]
        exact List.mem_append_right _ hd
      have nzero : n = 0 := by
        have ashape : post = List.replicate n (.top : Ty) := by
          apply (arrows_inj (eqC.trans (row_chain k n))).1
        cases n with
        | zero => rfl
        | succ n =>
          exfalso
          apply post_non_top .top
          rw [ashape, List.replicate_succ]
          simp
          rfl
      exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨bound, e⟩
    cases e with
    | inl e =>
      subst j
      -- Add one top domain per remaining lambda to the residual row.
      unfold branch
      rw [show i+(m+1)=i+1+m by omega]
      let a := m + (r - ts.length)
      have va : (row k a :: Γ)[i+1]? =
          some (row k (ts.length + (r - ts.length))) := by
        rw [show ts.length + (r - ts.length) = r by omega]
        simpa using v
      apply Has.perm (row_link k a)
      simpa [a] using
        (fit_row m (Γ := row k a :: Γ) (j := i+1) (k := k)
            (ts := ts) (r := r - ts.length) va)
    | inr e =>
      -- The requested equality is enough to spend every argument first.
      subst r
      unfold branch
      rw [show i+(m+1)=i+1+m by omega]
      cases j with
      | zero =>
        have va : (row k m :: Γ)[i+1]? = some (row k ts.length) := by
          simpa using v
        apply Has.perm (row_link k m)
        simpa using
          (fit_row m (Γ := row k m :: Γ) (j := i+1) (k := k)
            (ts := ts) (r := 0) va)
      | succ j =>
        let ds : List Ty := (List.range m).map (fun z => .q (k+1+z))
        have va : (arrows ds (.q k) :: Γ)[i+1]? = some (row k ts.length) := by
          simpa using v
        apply Has.perm (deep_rel (d := j+1) (by omega) m k)
        simpa [ds] using
          (fit_domains ds (Γ := arrows ds (.q k) :: Γ) (i := i+1)
            (k := k) (ts := ts) va)

end HP.Deep
