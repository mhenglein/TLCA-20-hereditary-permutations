import HP.Steps
import HP.Examples

namespace HP
open Tm

/-- Church booleans, with true selecting the first alternative. -/
def flag : Bool → Tm
  | true => lam (lam (var 1))
  | false => lam (lam (var 0))

def inc := lam (lam (lam (app (var 1) (app (app (var 2) (var 1)) (var 0)))))
def numeral : Nat → Tm
  | 0 => lam (lam (var 0))
  | k+1 => app inc (numeral k)

theorem inc_closed : Closed inc := by simp [inc, Closed, Scoped]
theorem numeral_closed (k : Nat) : Closed (numeral k) := by
  induction k with
  | zero => simp [numeral,Closed,Scoped]
  | succ _ ih => exact inc_closed.app ih

namespace Stream

def run (v x n : Tm) := app (app v x) n
def stop := lam (lam (var 0))
def more (r x n : Tm) :=
  lam (lam (app (var 1) (app (run (app r r) x (app inc n)) (var 0))))

/-- λr e k. (v e k) (λz x. x) (λz x. z (r r e (S k) x)). -/
def driver (v : Tm) :=
  lam (lam (lam (app (app (run v (var 1) (var 0)) stop) (more (var 4) (var 3) (var 2)))))

def core (v x : Tm) (k : Nat) :=
  run (app (driver v) (driver v)) x (numeral k)

def body (v x : Tm) (k : Nat) := app (core v x k) (var 0)
def stage (v x : Tm) (k : Nat) := lam (body v x k)

theorem driver_closed (h : Closed v) : Closed (driver v) := by
  simp [Closed, Scoped, driver, run, stop, more, inc, h.scoped]

theorem core_closed (h : Closed v) (g : Closed x) (k : Nat) : Closed (core v x k) :=
  (((driver_closed h).app (driver_closed h)).app g).app (numeral_closed k)

theorem stage_closed (h : Closed v) (g : Closed x) (k : Nat) : Closed (stage v x k) :=
  ⟨(core_closed h g k).scoped 1,Nat.zero_lt_succ _⟩

theorem unfold_core (h : Closed v) (g : Closed x) (k : Nat) :
    Steps (core v x k)
      (app (app (run v x (numeral k)) stop) (more (driver v) x (numeral k))) := by
  unfold core run
  have dr := driver_closed h
  refine Steps.trans (Steps.left (Steps.left (Steps.beta (a := driver v)))) ?_
  simp only [inst, sub, ren, up, push_zero, push_succ, run, more, stop, h.sub_eq, dr.ren_eq,
    inc_closed.sub_eq]
  refine Steps.trans (Steps.left Steps.beta) ?_
  simp only [inst, sub, ren, up, push_zero, push_succ, h.sub_eq, g.ren_eq, dr.sub_eq, inc_closed.sub_eq]
  refine Steps.trans Steps.beta ?_
  simp only [inst, sub, ren, up, push_zero, push_succ, h.sub_eq, g.sub_eq, dr.sub_eq,
    (numeral_closed k).ren_eq, inc_closed.sub_eq]
  exact .refl

theorem more_closed (dr : Closed r) (g : Closed x) (a : Closed n) :
    Closed (more r x n) := by
  simp [Closed, Scoped, more, run, inc, dr.scoped, g.scoped, a.scoped]

theorem hit (h : Closed v) (g : Closed x)
    (a : Steps (run v x (numeral k)) (flag true)) :
    Steps (stage v x k) (lam (fault 0)) := by
  apply Steps.lam
  apply Steps.trans (Steps.left (unfold_core h g k))
  apply Steps.trans (Steps.left (Steps.left (Steps.left a)))
  exact Steps.trans (Steps.left (Steps.left Steps.beta))
    (Steps.trans (Steps.left Steps.beta) Steps.beta)

theorem miss (h : Closed v) (g : Closed x)
    (a : Steps (run v x (numeral k)) (flag false)) :
    Steps (stage v x k) (lam (unary (body v x (k+1)))) := by
  apply Steps.lam
  apply Steps.trans (Steps.left (unfold_core h g k))
  apply Steps.trans (Steps.left (Steps.left (Steps.left a)))
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  apply Steps.trans (Steps.left Steps.beta)
  change Steps (app (lam (unary (body v x (k+1)))) (var 0)) _
  apply Steps.trans Steps.beta
  simp only [inst, unary, body, sub, up, push_zero, push_succ,
    (core_closed h g (k+1)).sub_eq]
  exact .refl

end Stream
end HP
