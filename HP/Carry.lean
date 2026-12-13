import HP.Balance

/-! Transport across marker introduction without bounding the witness
    on the flexible side. -/
namespace HP.Joint
open Ty Tm Decision Uniform

theorem chain_tag (xs : List Ty) : clearTags false (arrows xs (.q k)) = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [arrows_cons,clearTags,ih,Bool.and_false]

theorem result_clear (v : Γ[i]? = some X) (g : clearTags false X = true)
    (h : Has Γ (apps (var i) ts) A) (e : B ∈ parts A) : clearTags false B = true := by
  induction ts using snocInd generalizing A B with
  | nil =>
    have z : Limits .clean false (span X+1) X := ⟨Nat.lt_succ_self _,g⟩
    exact (transfer (.var (i := i) ⟨_,v,z⟩) h e).1.2
  | snoc ts t ih =>
    rw [apps_single] at h
    rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,U,V,z,a,_,p⟩|⟨_,z⟩ <;> cases z
    have b := ih a List.mem_cons_self
    have l : Limits .clean false (span V+1) V :=
      ⟨Nat.lt_succ_self _,(Bool.and_eq_true_iff.mp b).2⟩
    exact (l.part p).2

theorem no_chain (v : Γ[i]? = some X) (g : clearTags false X = true)
    (h : Has Γ (branch i m ts) (arrows ds (.q k))) : False := by
  induction m generalizing i Γ ds with
  | zero =>
    have e : arrows ds (.q k) ∈ parts (arrows ds (.q k)) := by
      cases ds <;> exact List.mem_cons_self
    have b := result_clear v g (ts := ts) h e
    rw [chain_tag] at b
    cases b
  | succ m ih =>
    cases ds with
    | nil => exact (has_lam_q h).elim
    | cons D ds =>
      unfold branch at h
      rw [show i+(m+1)=i+1+m by omega] at h
      exact ih (Γ := D::Γ) (i := i+1) (ds := ds) (by simpa using v) (has_lam_arr h)

theorem no_marker (v : Γ[i]? = some X) (g : clearTags false X = true)
    (h : Has Γ (branch i (m+1) ts) (.p d)) : False := by
  unfold branch at h
  rw [show i+(m+1)=i+1+m by omega] at h
  obtain ⟨Y,Z,r,b⟩ := has_lam_p h
  cases r with
  | @next xs ys _ k =>
    exact no_chain (Γ := _::Γ) (i := i+1) (m := m) (ds := xs.map Prod.fst)
      (k := k) (by simpa using v) g b

/-- A wide node has the same test at every larger arity. When the
    declaration is unbounded, the demand has no positive markers. -/
theorem no_endpoint (v : Γ[i]? = some X)
    (f : span X < ts.length ∨ Safe true Y)
    (h : Has Γ (branch i m ts) Y) (b : span Y < m) : acceptsEndless Y = true := by
  rcases f with l|a
  · exact wide_end v l h b
  clear v
  induction Y generalizing Γ i m with
  | top => rfl
  | p => cases a
  | q =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ => exact (has_lam_q h).elim
  | meet X Y ih jh =>
    rw [span] at b
    exact Bool.and_eq_true_iff.mpr ⟨ih (.fst h) (by omega) a.1,jh (.snd h) (by omega) a.2⟩
  | arr D E _ ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ b).elim
    | succ m =>
      rw [span] at b
      unfold branch at h
      rw [show i+(m+1)=i+1+m by omega] at h
      exact ih (Γ := D::Γ) (i := i+1) (m := m) (has_lam_arr h) (by omega) a.2

theorem wide (f : Slot s Γ i n) (l : n ≤ m) (w : n ≤ ts.length)
    (b : Limits s.flip true n Y) (h : Has Γ (branch i m ts) Y) :
    acceptsEndless Y = true ∧ span Y < n := by
  obtain ⟨X,v,r⟩ := f
  cases s with
  | flexible =>
    have e : Limits .fixed true n Y := b
    exact ⟨no_endpoint v (.inr e.2) h (Nat.lt_of_lt_of_le e.1 l),e.1⟩
  | first | clean =>
    have u : span Y < n := b.1
    exact ⟨wide_end v (Nat.lt_of_lt_of_le r.1 w) h (Nat.lt_of_lt_of_le u l),u⟩
  | fixed =>
    have k := Nat.lt_of_lt_of_le r.1 w
    have a : span Y < n := by
      rcases b with a|a
      · exact a
      by_cases y : Y = .top
      · subst Y; exact Nat.lt_of_le_of_lt (Nat.zero_le _) r.1
      obtain ⟨ds,j,rfl⟩ := a.end_tag y
      exact (Nat.not_le_of_gt k (tagged_limit v h)).elim
    exact ⟨wide_end v k h (Nat.lt_of_lt_of_le a l),a⟩

theorem overflow (f : Slot s Γ i n) (l : n ≤ m) (w : n ≤ ts.length) (r : n ≤ j) :
    Has Γ (branch i m ts) Y → Limits s.flip true n Y → Has Γ (branch i j us) Y := by
  intro h b
  obtain ⟨a,x⟩ := wide f l w b h
  exact long_enough (m := j) a (Nat.le_trans (Nat.le_of_lt x) r)

theorem marker (f : Slot s Γ i (n+1)) (l : m+1 ≤ ts.length)
    (g : ∀ Y, Limits s.flip false n Y →
      Agree s (Y::Γ) n (branch (i+1) m ts) (branch (i+1) m us))
    (b : Limits s.flip true (n+1) (.p d))
    (h : Has Γ (branch i (m+1) ts) (.p d)) :
    Has Γ (branch i (m+1) us) (.p d) := by
  obtain ⟨X,v,a⟩ := f
  cases s with
  | clean => exact (no_marker v a.2 h).elim
  | flexible =>
    have r : Safe true (.p d) := b.2
    cases r
  | first =>
    cases allow_marker b.2
    apply carry_first v (Nat.le_of_lt_succ a.1) l _ h
    exact fun Y e u T k z => g Y ⟨u,e⟩ T ⟨z,k⟩
  | fixed =>
    unfold branch at h ⊢
    rw [show i+(m+1)=i+1+m by omega] at h ⊢
    obtain ⟨Y,Z,r,e⟩ := has_lam_p h
    have p := plain_link r
    exact .perm r ((g Y (.inr p.1) Z (.inr p.2)).mp e)

theorem intro_agree (f : Slot s Γ i (n+1)) (l : m+1 ≤ ts.length) (r : m+1 ≤ us.length)
    (g : ∀ Y, Limits s.flip false n Y →
      Agree s (Y::Γ) n (branch (i+1) m ts) (branch (i+1) m us)) :
    Agree s Γ (n+1) (branch i (m+1) ts) (branch i (m+1) us) := by
  intro A a
  induction A with
  | top => exact iff_of_true .top .top
  | q => exact iff_of_false has_lam_q has_lam_q
  | p d => exact ⟨marker f l g a,marker f r (fun Y e => (g Y e).symm) a⟩
  | meet X Y ih jh =>
    have u := ih a.meet.1
    have v := jh a.meet.2
    exact ⟨fun h => .intro (u.mp (.fst h)) (v.mp (.snd h)),
      fun h => .intro (u.mpr (.fst h)) (v.mpr (.snd h))⟩
  | arr X Y =>
    unfold branch
    rw [show i+(m+1)=i+1+m by omega]
    have e := g _ a.arrow.1 _ a.arrow.2
    exact ⟨fun h => .lam (e.mp (has_lam_arr h)),fun h => .lam (e.mpr (has_lam_arr h))⟩

end HP.Joint
