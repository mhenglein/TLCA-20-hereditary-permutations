import HP.Short

/-! Before trying a marker, check that the head could supply a result tag.
    New variables are unknown. A free head must already have a tag. -/
namespace HP.Fixed
open Ty Tm Decision

def tagged (Γ : List Ty) (n : Nat) : Tm → Bool
  | .lam _ => true
  | .app f _ => tagged Γ n f
  | .var i => if i < n then true else Γ[i-n]?.any (fun X => !X.tags.isEmpty)

theorem tagged_of_has (h : Has Θ t A) (m : k ∈ A.tags) (g : Θ = Δ ++ Γ) :
    tagged Γ Δ.length t = true := by
  induction h generalizing k with
  | @var _ i X e =>
    rw [tagged]
    split
    · rfl
    · rename_i a
      rw [g,List.getElem?_append_right (Nat.le_of_not_lt a)] at e
      rw [e]
      cases b : X.tags with
      | nil => rw [b] at m; cases m
      | cons => simp [b]
  | lam => rfl
  | app _ _ ih _ => exact ih (List.mem_append_right _ m) g
  | intro _ _ ih jh =>
    rcases List.mem_append.mp m with a|a
    · exact ih a g
    · exact jh a g
  | fst _ ih => exact ih (List.mem_append_left _ m) g
  | snd _ ih => exact ih (List.mem_append_right _ m) g
  | top | perm => cases m

def possible (Γ : List Ty) (n : Nat) : Tm → Bool
  | .lam u => possible Γ (n+1) u
  | t => tagged Γ n t

theorem possible_chain (h : Has (Δ ++ Γ) t (arrows xs (.q k))) :
    possible Γ Δ.length t = true := by
  induction t generalizing Δ xs with
  | lam t ih =>
    cases xs with
    | nil => exact (has_lam_q h).elim
    | cons x xs => exact ih (Δ := x::Δ) (xs := xs) (has_lam_arr h)
  | _ => exact tagged_of_has h (result_mem _ _) rfl

theorem possible_link (r : Rel (d+1) X Y) (h : Has (X::Γ) t Y) :
    possible Γ 1 t = true := by
  cases r
  exact possible_chain (Δ := [_]) (Γ := Γ) h

end HP.Fixed
