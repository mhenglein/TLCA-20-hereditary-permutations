import HP.Uniform

/-! A complementary exact test when all the arguments can be left arbitrary. -/
namespace HP.Uniform
open Ty Tm Decision Family

def skip : Nat → List Ty → List Ty
  | 0, xs => xs
  | m+1, xs => skip m (consume xs emptyDemand)

/-- Check every possible number of applications of a head. The arguments
    are unconstrained, so the only usable domains are intersections of tops. -/
def ignoreArgs (xs : List Ty) : Ty → Bool
  | .top => true
  | .q _ | .p _ => false
  | .meet X Y => ignoreArgs xs X && ignoreArgs xs Y
  | .arr X Y => supply xs (.arr X Y) && ignoreArgs (consume xs emptyDemand) Y

def ArbitraryArgs (X Y : Ty) :=
  ∀ (m : Nat) (ts : List Tm), ts.length = m → Has [X] (branch 0 m ts) Y

theorem skip_sound (h : ∀ C ∈ xs, Has Γ f C) (e : C ∈ skip ts.length xs) :
    Has Γ (apps f ts) C := by
  induction ts generalizing xs f with
  | nil => exact h _ e
  | cons t ts ih =>
    apply ih (xs := consume xs emptyDemand) _ e
    intro B g
    obtain ⟨D,R,p,q,k⟩ := consume_mem.mp g
    exact part_typed (.app (h _ p) (empty_ok q)) k

theorem ignore_sound (e : ignoreArgs xs Y = true)
    (q : ∀ Δ : List Ty, Δ.length = m → ∀ C ∈ skip m xs, Has (Δ++Γ) u C) :
    Has Γ (lams m u) Y := by
  induction Y generalizing xs Γ m with
  | top => exact .top
  | q | p => cases e
  | meet A B ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    exact .intro (ih a q) (jh b q)
  | arr A B _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    cases m with
    | zero => exact Fixed.sound_offer (q [] rfl) _ a
    | succ m =>
      apply Has.lam
      apply ih b
      intro Δ l C k
      simpa only [List.append_assoc,List.singleton_append] using
        q (Δ++[A]) (by simp [l]) C k

theorem arbitrary_of_test (e : ignoreArgs (parts X) Y = true) : ArbitraryArgs X Y := by
  rintro m ts rfl
  apply ignore_sound e
  intro Δ l C k
  apply skip_sound _ k
  intro B g
  apply part_typed _ g
  apply Has.var
  rw [Nat.zero_add,← l,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem absent (z : Γ[j]? = none) (h : Has Γ (var j) X) : emptyDemand X = true := by
  induction X with
  | top => rfl
  | meet A B ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih (.fst h),jh (.snd h)⟩
  | _ =>
    rcases origins h List.mem_cons_self with ⟨_,_,e,v,_⟩|⟨_,_,_,_,e,_⟩|⟨_,e⟩ <;> cases e
    rw [z] at v
    cases v

theorem skip_next (m : Nat) (xs : List Ty) :
    skip (m+1) xs = consume (skip m xs) emptyDemand := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih => exact ih (consume xs emptyDemand)

theorem skip_complete (v : Γ[i]? = some X) (z : Γ[j]? = none)
    (h : Has Γ (apps (var i) (List.replicate m (var j))) A) (k : C ∈ parts A) :
    C ∈ skip m (parts X) := by
  induction m generalizing A C with
  | zero =>
    change Has Γ (var i) A at h
    rcases origins h k with ⟨_,_,e,l,p⟩|⟨_,_,_,_,e,_⟩|⟨_,e⟩ <;> cases e
    cases Option.some.inj (v.symm.trans l)
    exact p
  | succ m ih =>
    rw [List.replicate_succ',apps_single] at h
    rcases origins h k with ⟨_,_,e,_⟩|⟨_,_,D,R,e,f,u,t⟩|⟨_,e⟩ <;> cases e
    rw [skip_next]
    exact consume_mem.mpr ⟨D,R,ih f List.mem_cons_self,absent z u,t⟩

/-- A fresh free variable tests exactly the domains that ignore their input. -/
def Probe (Γ : List Ty) (xs : List Ty) (Y : Ty) :=
  ∀ m, ∃ u, Has Γ (lams m u) Y ∧ ∀ Δ : List Ty, Δ.length = m →
    ∀ A, Has (Δ++Γ) u A → parts A ⊆ skip m xs

theorem ignore_complete (a : acceptsEndless Y = true) (h : Probe Γ xs Y) :
    ignoreArgs xs Y = true := by
  induction Y generalizing Γ xs with
  | top => rfl
  | q | p => cases a
  | meet D R ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply ih (Γ := Γ) l
      intro m
      obtain ⟨u,g,w⟩ := h m
      exact ⟨u,.fst g,w⟩
    · apply jh (Γ := Γ) r
      intro m
      obtain ⟨u,g,w⟩ := h m
      exact ⟨u,.snd g,w⟩
  | arr D R _ ih =>
    apply Bool.and_eq_true_iff.mpr
    constructor
    · obtain ⟨u,g,w⟩ := h 0
      exact List.all_eq_true.mpr fun _ k => List.contains_iff_mem.mpr (w [] rfl _ g k)
    · apply ih (Γ := D::Γ) a
      intro m
      obtain ⟨u,g,w⟩ := h (m+1)
      refine ⟨u,has_lam_arr g,?_⟩
      intro Δ l A k
      exact w (Δ++[D]) (by simp [l]) A
        (by simpa only [List.append_assoc,List.singleton_append] using k)

theorem arbitrary_iff : ignoreArgs (parts X) Y = true ↔ ArbitraryArgs X Y := by
  refine ⟨arbitrary_of_test,fun h => ?_⟩
  let n := span X + span Y + 1
  have a := h n ((List.range n).map var) (by simp)
  have e := wide_end (X := X) (by rfl) (by simp [n]; omega) a (by unfold n; omega)
  apply ignore_complete (Γ := [X]) e
  intro m
  refine ⟨_,h m (List.replicate m (var (m+1))) (by simp),?_⟩
  intro Δ l A g C k
  apply skip_complete (X := X) _ _ g k
  · rw [Nat.zero_add,← l,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  · exact List.getElem?_eq_none (by simp [l])

theorem arbitrary_common (h : ArbitraryArgs X Y) : Common (.arr X Y) := by
  intro t _ f
  obtain ⟨b,w,m,ts,v,xs,p,g⟩ := Coverage.through_all f.hereditary 1
  exact (wh_iff w).mpr (.lam (v.steps.typed.mpr
    (h m ts (g.length_eq.symm.trans (p.length_eq.trans List.length_range)))))

end HP.Uniform
