import HP.Polarity

/-! For the first marker the two sides of a link are identical.
    Matching the old head gives a useful finite bound on this witness. -/
namespace HP.Decision
open Tm

def span : Ty → Nat
  | .top | .p _ | .q _ => 0
  | .meet X Y => max (span X) (span Y)
  | .arr X Y => max (span X) (span Y) + 1

/-- Positive occurrences are limited to p₁. Negative ones are arbitrary. -/
def permit (b : Bool) : Ty → Bool
  | .top | .q _ => true
  | .p d => !b || d == 0
  | .meet X Y => permit b X && permit b Y
  | .arr X Y => permit (!b) X && permit b Y

def Allows (b : Bool) (A : Ty) := permit b A = true

theorem Safe.allows (s : Safe b A) : Allows b A := by
  unfold Allows
  induction A generalizing b with
  | meet X Y ih jh | arr X Y ih jh =>
    exact Bool.and_eq_true_iff.mpr ⟨ih s.1,jh s.2⟩
  | p => cases b <;> simp_all [Safe,permit]
  | _ => rfl

theorem allow_meet : Allows b (.meet X Y) ↔ Allows b X ∧ Allows b Y :=
  Bool.and_eq_true_iff

theorem allow_arr : Allows b (.arr X Y) ↔ Allows (!b) X ∧ Allows b Y :=
  Bool.and_eq_true_iff

theorem allow_marker (s : Allows true (.p d)) : d = 0 := by
  simpa [Allows,permit] using s

def row (k : Nat) : Nat → Ty
  | 0 => .q k
  | n+1 => .arr .top (row k n)

theorem row_span (k n : Nat) : span (row k n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row,span,ih]

theorem row_tags (k n : Nat) : (row k n).tags = [k] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row,Ty.tags,ih]

theorem row_link (k n : Nat) : Rel 1 (row k n) (row k n) := by
  let xs : List Link := List.replicate n (.top,.top)
  have h (x : Link) (m : x ∈ xs) : x = (.top,.top) := (List.mem_replicate.mp m).2
  have a : arrows (xs.map Prod.fst) (.q k) = row k n ∧
      arrows (xs.map Prod.snd) (.q k) = row k n := by
    clear h
    unfold xs
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp only [List.replicate_succ,List.map_cons,arrows_cons,row,ih.1,ih.2,and_self] <;> trivial
  have r := Rel.next (d := 0) (k := k) (xs := xs)
    (fun x m => by rw [h x m]; exact .zero)
    (by
      constructor
      · intro x m
        rw [h x m]
        simp [tagsOf,Ty.tags]
      · suffices aux : ∀ us : List Link, (∀ x ∈ us, x = (.top,.top)) →
            us.Pairwise (fun x y => ∀ j ∈ tagsOf x, j ∉ tagsOf y) from aux xs h
        intro us
        induction us with
        | nil => exact fun _ => .nil
        | cons x us ih =>
          intro g
          apply List.pairwise_cons.mpr
          exact ⟨fun _ _ => by rw [g x (by simp)]; simp [tagsOf,Ty.tags],
            ih (fun _ e => g _ (by simp [e]))⟩)
    (List.Perm.refl xs)
  simpa [a.1,a.2] using r

theorem link_row (r : Rel 1 X Y) : ∃ k n, X = row k n ∧ Y = row k n := by
  cases r with
  | @next xs ys _ k f _ p =>
    have all (us : List Link) (v : ∀ x ∈ us, Rel 0 x.1 x.2) :
        arrows (us.map Prod.snd) (.q k) = row k us.length ∧
        arrows (us.map Prod.fst) (.q k) = row k us.length := by
      induction us with
      | nil => exact ⟨rfl,rfl⟩
      | cons x us ih =>
        have a := (v x (by simp)).zero_eq
        obtain ⟨b,c⟩ := ih (fun _ m => v _ (by simp [m]))
        simp [row,a.1,a.2,b,c]
    refine ⟨k,xs.length,?_,(all xs f).2⟩
    rw [← p.length_eq]
    exact (all ys (fun _ m => f _ (p.mem_iff.mp m))).1

/-- Every tag of a neutral result is inherited from the head.
    In particular an atomic result still pays for all arguments. -/
theorem spine_bound (v : Γ[j]? = some X) (h : Has Γ (apps (var j) ts) A) :
    (∀ k ∈ A.tags, k ∈ X.tags) ∧
      (span A + ts.length ≤ span X ∨ (span A = 0 ∧ A.tags = [])) := by
  generalize e : apps (var j) ts = t at h
  induction h generalizing ts with
  | var x =>
    induction ts using snocInd with
    | nil =>
      change Tm.var _ = Tm.var _ at e
      cases e
      cases Option.some.inj (v.symm.trans x)
      exact ⟨fun _ a => a,.inl (Nat.le_refl _)⟩
    | snoc => rw [apps_single] at e; cases e
  | app _ _ ih _ =>
    induction ts using snocInd with
    | nil => cases e
    | snoc xs t _ =>
      rw [apps_single] at e
      obtain ⟨a,b⟩ := ih v (Tm.app.inj e).1
      simp only [span] at b
      simp only [List.length_append,List.length_cons,List.length_nil]
      exact ⟨fun _ m => a _ (List.mem_append_right _ m),.inl (by omega)⟩
  | intro _ _ ih jh =>
    obtain ⟨a,b⟩ := ih v e
    obtain ⟨c,d⟩ := jh v e
    rw [span,Ty.tags]
    refine ⟨fun k m => (List.mem_append.mp m).elim (a k) (c k),?_⟩
    rcases b with b|⟨b,g⟩ <;> rcases d with d|⟨d,w⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega,by rw [g,w]; rfl⟩
  | fst _ ih =>
    obtain ⟨b,c⟩ := ih v e
    simp only [span,Ty.tags,List.append_eq_nil_iff] at c
    refine ⟨fun _ m => b _ (List.mem_append_left _ m),?_⟩
    rcases c with a|⟨a,m,_⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega,m⟩
  | snd _ ih =>
    obtain ⟨b,c⟩ := ih v e
    simp only [span,Ty.tags,List.append_eq_nil_iff] at c
    refine ⟨fun _ m => b _ (List.mem_append_right _ m),?_⟩
    rcases c with a|⟨a,_,m⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega,m⟩
  | top => exact ⟨by simp [Ty.tags],.inr ⟨rfl,rfl⟩⟩
  | lam | perm => exact ((neu_stop _ _).2 _ e).elim

theorem old_row (v : Γ[j]? = some X)
    (h : Has Γ (lams m (apps (var (j+m)) ts)) (row k a)) :
    k ∈ X.tags ∧ a + ts.length ≤ span X + m := by
  induction m generalizing a Γ j with
  | zero =>
    obtain ⟨f,g⟩ := spine_bound v h
    rw [row_span,row_tags] at g
    exact ⟨f k (by simp [row_tags]),g.resolve_right (by simp)⟩
  | succ m ih =>
    cases a with
    | zero => exact (has_lam_q h).elim
    | succ a =>
      rw [show j+(m+1)=j+1+m by omega] at h
      obtain ⟨f,g⟩ := ih (j := j+1) (Γ := .top::Γ) (a := a) (by simpa using v) (has_lam_arr h)
      exact ⟨f,by omega⟩

/-- At a proper subtree of a permutation the old head persists.
    After consuming one lambda for p₁, its span bounds both witnesses. -/
theorem first_choices (v : Γ[j]? = some X) (size : m < ts.length)
    (r : Rel 1 Y Z) (h : Has (Y::Γ) (lams m (apps (var (j+1+m)) ts)) Z) :
    ∃ k ∈ X.tags, ∃ a, a < span X ∧ Y = row k a ∧ Z = row k a := by
  obtain ⟨k,a,rfl,rfl⟩ := link_row r
  obtain ⟨f,g⟩ := old_row (j := j+1) (by simpa using v) h
  exact ⟨k,f,a,by omega,rfl,rfl⟩

theorem row_allowed (b : Bool) (k n : Nat) : Allows b (row k n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact allow_arr.mpr ⟨rfl,ih⟩

theorem row_room (h : Has Γ (lams m t) (row k a)) : m ≤ a := by
  induction m generalizing Γ a with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases a with
    | zero => exact (has_lam_q h).elim
    | succ a => exact Nat.succ_le_succ (ih (has_lam_arr h))

theorem first_bound (v : Γ[j]? = some X) (r : Rel 1 Y Z)
    (h : Has (Y::Γ) (lams m (apps (var (j+1+m)) ts)) Z) :
    ts.length ≤ span X := by
  obtain ⟨k,a,rfl,rfl⟩ := link_row r
  have b := row_room h
  have e := (old_row (j := j+1) (by simpa using v) h).2
  omega

end HP.Decision
