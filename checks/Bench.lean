import HP

/-! Timings of complete calls in Lean's evaluator. The benchmark has no
    role in the proof. All instances are deterministic and constructed here. -/
open HP HP.Tm HP.Ty

namespace Bench

def atoms : List Ty := [.top,.q 0,.p 0,.p 1]
def pool := atoms ++ atoms.flatMap fun x =>
  (atoms.map (Ty.arr x)) ++ (atoms.map (Ty.meet x))
def targets := pool.flatMap fun x => pool.map (Ty.arr x)

def constant := lam (lam (var 1))
def eta := Constraint.Example.eta

def twice := lam (lam (app (app (var 1) (var 0)) (var 0)))
def double := lam (app (var 0) (var 0))
def row (a b : Nat) := arr (q a) (q b)
def flip := Constraint.Example.target 1 2 0

-- Each entry has a label, batch size, expected count, and two versions.
structure Case where
  name : String
  batch : Nat
  yes : Nat
  old : Unit → Nat
  new : Unit → Nat

def fixed (label : String) (n : Nat) (b : Bool) (t : Tm) (A : Ty) : Case :=
  ⟨label,n,b.toNat,fun _ => (Fixed.test t A).toNat,fun _ => (Constraint.test t A).toNat⟩

def count (f : Ty → Bool) : Nat :=
  targets.foldl (fun s a => s + (f a).toNat) 0

def group (label : String) (f g : Ty → Bool) : Case :=
  ⟨label,1,76,fun _ => count f,fun _ => count g⟩

def trio (d : Nat) : Case :=
  let x := Joint.encode Deep.Trio.D (Deep.Trio.demands d)
  ⟨s!"trio-{d+1}",1,1,fun _ => (Deep.viaChildren x).toNat,
    fun _ => (Constraint.viaChildren x).toNat⟩

def cases : List Case := [
  fixed "eta-p1" 200 true eta (.p 0),
  fixed "eta-p8" 8 true eta (.p 7),
  fixed "short-tag" 200 true constant (.arr (.q 0) (.p 1)),
  fixed "tag-200" 4 true constant (.arr (.q 200) (.p 0)),
  fixed "separated" 100 true constant (.arr (row 1 0) (.p 1)),
  fixed "inner-head" 100 false (lam (lam (var 0))) (.p 1),
  fixed "shared-yes" 100 true twice (arr (arr (q 0) (row 0 0)) (p 0)),
  fixed "shared-no" 10 false twice (arr (arr (q 1) (row 0 0)) (p 0)),
  fixed "self-app" 100 false double (.p 1),
  group "direct-1296" (fun A => (Deep.counterexample A).isNone)
    (fun A => (Constraint.counterexample A).isNone),
  group "tables-1296" Deep.viaChildren Constraint.viaChildren,
  trio 1, trio 7]

-- Isolate the expensive control from the standard suite.
def slow := fixed "tag-2" 1 true constant (.arr (.q 2) (.p 1))

-- Check only the symbolic solver on these. No timings are imputed
-- to the original method when its menu would be very large.
def extra : List Case := [
  fixed "tag-8" 100 true constant (.arr (.q 8) (.p 1)),
  fixed "collision" 100 false constant (.arr (row 1 1) (.p 1)),
  fixed "flip-p2" 100 true eta (flip 1),
  fixed "flip-p16" 100 true eta (flip 15),
  fixed "self-p16" 100 false double (.p 15),
  fixed "need-3" 5 true (Decision.Need.term 3) Decision.Need.goal]

-- Force every result before the clock stops. The timed function is an
-- argument of the loop so that each iteration calls it again.
@[noinline] def batch (n : Nat) (f : Unit → Nat) : IO Nat := do
  let mut total := 0
  for _ in [:n] do
    total := total + f ()
  return total

def timeOne (c : Case) (old : Bool) (iteration : Nat) : IO Unit := do
  let f := if old then c.old else c.new
  let start ← IO.monoNanosNow
  let r ← batch c.batch f
  let stop ← IO.monoNanosNow
  if r != c.batch * c.yes then throw (IO.userError s!"{c.name} expected {c.yes}, got total {r}")
  let which := if old then "original" else "constraints"
  IO.println s!"{c.name},{iteration},{which},{c.batch},{r},{stop-start}"
  (← IO.getStdout).flush

end Bench

def main (args : List String) : IO Unit := do
  let repeats := (args.head?.bind String.toNat?).getD 7
  let labels := args.drop 1
  IO.println "case,round,algorithm,batch,total_yes,elapsed_ns"
  let tests := if labels.contains "tag-2" then Bench.slow :: Bench.cases else Bench.cases
  for c in tests do
    if labels.isEmpty || labels.contains c.name then
      for i in [:repeats+1] do
        let first := i % 2 == 0
        Bench.timeOne c first i
        Bench.timeOne c (!first) i
  for c in Bench.extra do
    if labels.isEmpty || labels.contains c.name then
      for i in [:repeats+1] do
        Bench.timeOne c false i
