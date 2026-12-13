import HP.Width

/-! At any fixed type demand, a sufficiently wide finite node can be replaced
    by a term emitting lambdas forever. Its Böhm tree has no head. -/
namespace HP.Family
open Tm Ty

def gen := lam (lam (app (var 1) (var 1)))
def endless := app gen gen

theorem closed_endless : Closed endless := by simp [Closed,endless,gen,Scoped]
theorem unfold_endless : WH endless (lam endless) := WH.beta

theorem endless_no_head (h : Head endless l i ts) : False := by
  induction l generalizing i ts with
  | zero =>
    cases h with
    | neu w => exact w.neu_not_lam unfold_endless
  | succ l ih =>
    cases h with
    | lam w a =>
      cases w.lam_unique unfold_endless
      exact ih a

theorem width_bound (g : Bound Γ j N)
    (h : Has Γ (lams m (apps (.var (j+m)) ts)) (arrows ds (.q k))) :
    ts.length ≤ N := by
  induction m generalizing j Γ ds with
  | zero =>
    have a := charge (ts := ts) g h
    cases ds <;> simp only [arrows_nil,arrows_cons,weight] at a <;> omega
  | succ m ih =>
    cases ds with
    | nil => exact (has_lam_q h).elim
    | cons A xs =>
      have b := has_lam_arr h
      rw [show j + (m+1) = j+1+m by omega] at b
      exact ih (shift g A) b

/-- If the spine costs more than the old variable can supply, only a
    finite sequence of lambda introductions ending in the top rule can work.
    In particular a marker at any remaining depth cannot help. -/
theorem wide_transfer (g : Bound Γ j N) (wide : N < ts.length)
    (small : weight A < m) (h : Has Γ (lams m (apps (.var (j+m)) ts)) A) :
    Has Γ endless A := by
  induction A generalizing Γ j m with
  | top => exact .top
  | meet X Y ih jh =>
    rw [weight] at small
    exact .intro (ih g (by omega) (.fst h)) (jh g (by omega) (.snd h))
  | q k =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ small).elim
    | succ m => exact (has_lam_q h).elim
  | p d =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ small).elim
    | succ m =>
      obtain ⟨X,Y,r,v⟩ := has_lam_p h
      rw [show j + (m+1) = j+1+m by omega] at v
      cases r with
      | next =>
        have b := width_bound (shift g _) v
        exact (Nat.not_lt_of_ge b wide).elim
  | arr X Y _ ih =>
    rw [weight] at small
    cases m with
    | zero => exact (Nat.not_lt_zero _ small).elim
    | succ m =>
      have b := has_lam_arr h
      rw [show j + (m+1) = j+1+m by omega] at b
      exact (wh_iff unfold_endless).mpr (.lam (ih (shift g X) (by omega) b))

def wide (w : Nat) := lams w (apps (var w) ((List.range w).map Tm.var))
def chain : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => unary (chain n t)

/-- The child of a unary node has a bounded demand. Even if the node
    is typed by marker introduction, the new binding has the weight of
    the result type forced by applying the old variable. -/
theorem unary_transfer (g : Bound Γ 0 N) (small : weight A ≤ N)
    (f : ∀ {Δ : List Ty} {X}, Bound Δ 0 N → weight X ≤ N → Has Δ t X → Has Δ u X)
    (h : Has Γ (unary t) A) : Has Γ (unary u) A := by
  induction A with
  | top => exact .top
  | q k => exact (has_lam_q h).elim
  | meet X Y ih jh =>
    rw [weight] at small
    exact .intro (ih (by omega) (.fst h)) (jh (by omega) (.snd h))
  | arr X Y =>
    rw [weight] at small
    have b : Bound (X::Γ) 0 N := first (by omega)
    exact .lam (transfer (shift g X) (fun _ => f b) (has_lam_arr h))
  | p d =>
    obtain ⟨X,Y,r,v⟩ := has_lam_p h
    have z := charge (ts := [t]) (shift g X) v
    have eq := link_weight r
    have b : Bound (X::Γ) 0 N := first (by omega)
    exact .perm r (transfer (shift g X) (fun _ => f b) v)

theorem chain_transfer (hw : N < w) (g : Bound Γ 0 N) (small : weight A ≤ N)
    (h : Has Γ (chain n (wide w)) A) : Has Γ (chain n endless) A := by
  induction n generalizing Γ A with
  | zero =>
    apply wide_transfer (ts := (List.range w).map Tm.var) (m := w) g
    · simpa using hw
    · omega
    · simpa only [Nat.zero_add,chain,wide] using h
  | succ n ih => exact unary_transfer g small (fun b => ih b) h

end HP.Family
