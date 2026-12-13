import HP.Under
import HP.HeadMatch

/-! The endpoint test is a parameter. At fixed width, any implementation
    that solves Shape on the current names gives exactly the same answers. -/
namespace HP.Matching
open Fixed Decision Tm Constraint

abbrev Engine := Nat → Ty → Ty → Check

def Accurate (b w : Nat) (eng : Engine) :=
  ∀ {n d X Y}, Fits n X → Fits n Y → Under b n (eng d X Y)
    (fun ρ => Shape w d (val ρ X) (val ρ Y))

def chooseLinks (eng : Engine) (w d : Nat) (Γ : List Ty) (t : Tm)
    (body : Ty → Ty → Check) : Check :=
  match forced Γ t with
  | some xs => fun k => anyOf xs fun x => eng (d+1) x.1 x.2 (body x.1 x.2 k)
  | none => fun k => witness w d Γ t fun x => body x.1 x.2 k

theorem chooseLinks_ok {body : Ty → Ty → Check} (acc : Accurate b w eng) (h : FitsAll n Γ)
    (v : ∀ m, n ≤ m → ∀ x, Ready m x → Under b m (body x.1 x.2)
      (fun ρ => Body w (Γ.map (val ρ)) t (val ρ x.1) (val ρ x.2))) :
    Under b n (chooseLinks eng w d Γ t body)
      (fun ρ => ∃ X Y, Shape w (d+1) X Y ∧ Body w (Γ.map (val ρ)) t X Y) := by
  intro k Q a z fix
  unfold chooseLinks
  cases e : forced Γ t with
  | some xs =>
    have one (x) (i : x ∈ xs) :
        Spec n (eng (d+1) x.1 x.2 (body x.1 x.2 k))
          (fun ρ => (Shape w (d+1) (val ρ x.1) (val ρ x.2) ∧
            Body w (Γ.map (val ρ)) t (val ρ x.1) (val ρ x.2)) ∧ Q ρ) := by
      have u := forced_ready h e x i
      apply ((acc u.1 u.2).both (v n (Nat.le_refl _) x u) ?_) k Q a z fix
      intro ρ σ l
      dsimp only
      rw [agree_ctx l h,agree_val l u.1,agree_val l u.2]
    apply (any_spec one).change
    intro ρ
    dsimp only
    rw [forced_iff e]
    constructor
    · exact fun ⟨x,i,g,q⟩ => ⟨⟨x,i,g⟩,q⟩
    · exact fun ⟨⟨x,i,g⟩,q⟩ => ⟨x,i,g,q⟩
  | none =>
    let q := fun x : Link => fun ρ : Env =>
      (meaning w t (x.1::Γ.map (val ρ))).test x.2 ∧ Q ρ
    have g : ∀ x, Stable n (q x) := by
      intro x ρ σ e
      unfold q
      rw [agree_ctx e h,a _ _ e]
    have f := select_spec (generate_spec w d) (plans w Γ t)
    apply (f n _ q g (fun m l x u => v m l x u k Q (a.up l) (z.up l) fix)).change
    intro ρ
    constructor
    · rintro ⟨x,⟨s,_⟩,r,e⟩
      exact ⟨⟨_,_,s,r⟩,e⟩
    · rintro ⟨⟨X,Y,s,r⟩,e⟩
      exact ⟨(X,Y),⟨s,admits_typed s (meaning_sound r)⟩,r,e⟩

def guardCheck (v : Bool) : Check := if v then id else fun _ => reject

theorem guard_ok (v : Bool) : Checks n (guardCheck v) (fun _ => v = true) := by
  cases v
  · simpa [guardCheck] using (no (n := n))
  · simpa [guardCheck] using (yes (n := n))

def checkMarker (eng : Engine) (w d : Nat) (Γ : List Ty) (t : Tm)
    (body : Ty → Ty → Check) : Check :=
  if eligible 1 t then guardCheck (lead w (d+1) t == some 0)
  else chooseLinks eng w d Γ t body

def checkIntro (eng : Engine) (w : Nat) (Γ : List Ty) (t : Tm) (body : Ty → Ty → Check) : Ty → Check
  | .top => id
  | .q _ => fun _ => reject
  | .arr X Y => body X Y
  | .meet X Y => fun k => checkIntro eng w Γ t body X (checkIntro eng w Γ t body Y k)
  | .p d => checkMarker eng w d Γ t body

def runMatch (eng : Engine) (w : Nat) : Tm → List Ty → Search
  | .var i, Γ => provide (fromSlot Γ i)
  | .app f a, Γ => provide (applyArg (runMatch eng w f Γ).out (runMatch eng w a Γ).test)
  | .lam t, Γ => ⟨fun _ => reject,checkIntro eng w Γ t (fun X => (runMatch eng w t (X::Γ)).test)⟩

def CorrectRun (b : Nat) (eng : Engine) (w : Nat) (t : Tm) :=
  ∀ n Γ, FitsAll n Γ →
    Exact b n (runMatch eng w t Γ) (fun ρ => meaning w t (Γ.map (val ρ)))

theorem body_ok (ih : CorrectRun b eng w t) (h : FitsAll n Γ) (u : Ready n x) :
    Under b n ((runMatch eng w t (x.1::Γ)).test x.2)
      (fun ρ => (meaning w t (val ρ x.1 :: Γ.map (val ρ))).test (val ρ x.2)) :=
  (ih n _ (List.forall_mem_cons.mpr ⟨u.1,h⟩)).2 _ u.2

theorem checkIntro_ok (acc : Accurate b w eng) (ih : CorrectRun b eng w t) (g : FitsAll n Γ) (a : Fits n A) :
    Under b n (checkIntro eng w Γ t (fun X => (runMatch eng w t (X::Γ)).test) A)
      (fun ρ => (meaning w (lam t) (Γ.map (val ρ))).test (val ρ A)) := by
  induction A with
  | top => exact under_of yes
  | q => exact under_of no
  | arr X Y => exact body_ok (x := (X,Y)) ih g a.split
  | p d =>
    rw [checkIntro,checkMarker]
    split
    · rename_i e
      apply (under_of (guard_ok _)).change
      intro ρ _
      exact beq_iff_eq.trans (lead_marker_iff e)
    · exact chooseLinks_ok acc g fun _ l _ u => body_ok ih (g.up l) u
  | meet X Y u v =>
    have s := Fits.split (X := X) (Y := Y) a
    apply (u s.1).both (v s.2)
    intro ρ σ e; dsimp only; rw [agree_ctx e g,agree_val e s.2]

theorem runMatch_ok (t : Tm) (acc : Accurate b w eng) : CorrectRun b eng w t := by
  induction t with
  | var i =>
    intro n Γ g
    apply demand_ok (fun k q l h _ => slot_ok g i k q l h)
    intro X ρ σ e; dsimp only; rw [agree_ctx e g]
  | app f t ih jh =>
    intro n Γ g
    have u (X : Ty) : Stable n
        (fun ρ => (meaning w t (Γ.map (val ρ))).test X) := by
      intro ρ σ e; dsimp only; rw [agree_ctx e g]
    apply demand_ok (argument_ok (ih n Γ g).1 u (jh n Γ g).2)
    intro X ρ σ e; dsimp only; rw [agree_ctx e g]
  | lam t ih =>
    intro n Γ g
    refine ⟨?_,fun _ a => checkIntro_ok acc ih g a⟩
    intro k q h e _
    exact impossible fun _ ⟨_,u,_⟩ => u

def attempt (eng : Engine) (w : Nat) (t : Tm) (A : Ty) : Bool :=
  sat (bound A) ((runMatch eng w t []).test A)

theorem attempt_iff (acc : Accurate (bound A) w eng) :
    attempt eng w t A = true ↔ (meaning w t []).test A := by
  have g := (runMatch_ok t acc (bound A) [] (by simp [FitsAll])).2 A (fitsBound A)
  rw [attempt,under_sat g]
  constructor
  · rintro ⟨ρ,c,f⟩
    have l : val ρ A = A := (agree_val (σ := id) f (fitsBound A)).trans (val_id A)
    simpa only [l,List.map_nil] using c
  · intro c; exact ⟨id,by simpa only [val_id,List.map_nil] using c,fun _ _ => rfl⟩

end HP.Matching
