import HP.Rigid

/-! A wide node rules out every marker on the result spine of an
    all-trees demand. Smaller widths then require only independent checks. -/
namespace HP.Uniform
open Ty Tm Decision Fixed

theorem tagged_limit (v : Γ[i]? = some X)
    (h : Has Γ (branch i m ts) (arrows ds (.q k))) : ts.length ≤ span X := by
  induction m generalizing i Γ ds with
  | zero =>
    have b := (spine_bound v (ts := ts) h).2
    have e := result_mem ds k
    rcases b with a|⟨_,a⟩
    · exact Nat.le_trans (Nat.le_add_left ..) a
    · rw [a] at e; cases e
  | succ m ih =>
    cases ds with
    | nil => exact (has_lam_q h).elim
    | cons D ds =>
      unfold branch at h
      rw [show i+(m+1)=i+1+m by omega] at h
      exact ih (Γ := D::Γ) (i := i+1) (ds := ds) (by simpa using v) (has_lam_arr h)

theorem any_marker_limit (v : Γ[i]? = some X)
    (h : Has Γ (branch i (m+1) ts) (.p d)) : ts.length ≤ span X := by
  unfold branch at h
  rw [show i+(m+1)=i+1+m by omega] at h
  obtain ⟨Y,Z,r,g⟩ := has_lam_p h
  cases r with
  | @next xs ys _ k =>
    exact tagged_limit (i := i+1) (Γ := _::Γ) (m := m)
      (ds := xs.map Prod.fst) (k := k) (by simpa using v) g

theorem wide_end (v : Γ[i]? = some X) (l : span X < ts.length)
    (h : Has Γ (branch i m ts) Y) (b : span Y < m) : acceptsEndless Y = true := by
  induction Y generalizing Γ i m with
  | top => rfl
  | meet P Q u w =>
    rw [span] at b
    exact Bool.and_eq_true_iff.mpr ⟨u v (.fst h) (by omega),w v (.snd h) (by omega)⟩
  | q =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ => exact (has_lam_q h).elim
  | p =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ => exact (Nat.not_le_of_gt l (any_marker_limit v h)).elim
  | arr D E _ ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ m =>
      rw [span] at b
      unfold branch at h
      rw [show i+(m+1)=i+1+m by omega] at h
      exact ih (Γ := D::Γ) (i := i+1) (m := m) (by simpa using v) (has_lam_arr h) (by omega)

theorem long_enough (e : acceptsEndless Y = true) (s : span Y ≤ m) :
    Has Γ (lams m t) Y := by
  induction Y generalizing Γ m with
  | top => exact .top
  | p | q => cases e
  | meet P Q ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [span] at s
    exact .intro (ih a (by omega)) (jh b (by omega))
  | arr D E _ ih =>
    rw [span] at s
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ s).elim
    | succ m => exact .lam (ih (m := m) e (by omega))

/-- Strip the initial lambdas. Their declarations are exactly the slots
    available to the children. Keep the old head separate from these slots. -/
theorem under (step : Expand n) (a : PairwiseRel (TreeAt w d) xs ts)
    (head : Slot Γ (n+1) j) (b : span Y < n+1) (p : Demand Y)
    (e : acceptsEndless Y = true)
    (s : ∀ i ∈ xs, m ≤ i → Slot Γ n (i-m))
    (h : ∀ us, PairwiseRel (Compact n) xs us → Has Γ (branch j m us) Y) :
    Has Γ (branch j m ts) Y := by
  induction Y generalizing Γ j m with
  | top => exact .top
  | p | q => cases e
  | meet P Q ih jh =>
    obtain ⟨l,r⟩ := demand_meet.mp p
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
    rw [span] at b
    exact .intro (ih head (by omega) l u s (fun us c => .fst (h us c)))
      (jh head (by omega) r v s (fun us c => .snd (h us c)))
  | arr D E _ ih =>
    cases m with
    | zero =>
      exact spine step a (fun i k => s i k (Nat.zero_le _)) head h
    | succ m =>
      obtain ⟨r,q⟩ := demand_arr.mp p
      rw [span] at b
      unfold branch at *
      rw [show j+(m+1)=j+1+m by omega] at h ⊢
      apply Has.lam
      apply ih (Γ := D::Γ) (j := j+1) (m := m) _ (by omega) q e _
        (fun us c => has_lam_arr (h us c))
      · obtain ⟨T,v,g,k⟩ := head
        exact ⟨T,by simpa using v,g,k⟩
      · intro i k le
        by_cases eq : i = m
        · subst i
          rw [Nat.sub_self]
          exact ⟨D,rfl,r,by omega⟩
        obtain ⟨T,v,g,u⟩ := s i k (by omega)
        rw [show i-m=i-(m+1)+1 by omega]
        exact ⟨T,by simpa using v,g,u⟩

theorem expand (n : Nat) : Expand n := by
  induction n with
  | zero =>
    intro Γ i Y _ _ b
    exact (Nat.not_lt_zero _ b).elim
  | succ n step =>
    intro Γ i Y head p b h w d t g
    have endok : acceptsEndless Y = true := by
      obtain ⟨X,v,_,l⟩ := head
      exact wide_end v (by simpa using l : span X < ((List.range (n+1)).map var).length)
        (h _ (.inl rfl)) b
    cases d with
    | zero =>
      change t = var i at g
      subst t
      exact h _ (leaf _)
    | succ d =>
      obtain ⟨m,xs,us,_,perm,k,rfl⟩ := g
      by_cases le : m ≤ n
      · apply under step k head b p endok _ (fun vs v => h _ (.inr ⟨m,xs,vs,le,perm,v,rfl⟩))
        intro j z jle
        exact (Nat.not_lt_of_ge jle (List.mem_range.mp (perm.mem_iff.mp z))).elim
      · exact long_enough (m := m) endok (by omega)

end HP.Uniform
