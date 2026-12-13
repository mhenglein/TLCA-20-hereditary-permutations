import HP

/-! Timings of complete calls in Lean's evaluator. The benchmark has no
    role in the proof. All instances are deterministic and constructed here. -/
open HP HP.Tm HP.Ty

namespace MatchBench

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
  ⟨label,n,b.toNat,fun _ => (Constraint.test t A).toNat,fun _ => (Matching.test t A).toNat⟩

def count (f : Ty → Bool) : Nat :=
  targets.foldl (fun s a => s + (f a).toNat) 0

def group (label : String) (f g : Ty → Bool) : Case :=
  ⟨label,1,76,fun _ => count f,fun _ => count g⟩

def trio (d : Nat) : Case :=
  let x := Joint.encode Deep.Trio.D (Deep.Trio.demands d)
  ⟨s!"trio-{d+1}",1,1,fun _ => (Constraint.viaChildren x).toNat,
    fun _ => (Matching.viaChildren x).toNat⟩

def rev (n d : Nat) (bad := false) : Ty :=
  let xs := (List.range n).map fun i => q (i+1)
  let ys := if bad then xs.reverse.dropLast ++ [q (n+1)] else xs.reverse
  arr (arr (arrows xs (q 0)) (arrows ys (q 0))) (p d)

def nest (n : Nat) (bad := false) : Ty :=
  let xs := (List.range n).map fun i => row (2*i+1) (2*i+2)
  let ys := if bad then xs.reverse.dropLast ++ [row 3 2] else xs.reverse
  arr (arr (arrows xs (q 0)) (arrows ys (q 0))) (p 2)

def flat (is : List Nat) := lam (Decision.branch 0 is.length (is.map var))

def viaArg := lam (lam (app (var 1) (lam (var 0))))

-- y is introduced by a generated outer link. Its name is still
-- symbolic when the inner marker asks for the diagonal link on y.
def inner := lam (lam (lam (app (app (var 2) (lam (var 1))) (app (var 0) (var 0)))))
def innerGoal := arr (arr (p 0) (row 1 0)) (p 1)

def atWidth (label : String) (n w : Nat) (b : Bool) (t : Tm) (A : Ty) : Case :=
  ⟨label,n,b.toNat,fun _ => (Constraint.trial w t A).toNat,fun _ => (Matching.trial w t A).toNat⟩

-- Full negative test is separate so its baseline can be time-limited.
def slow := fixed "double-p2" 1 false (flat [0,0]) (.p 1)

def cases : List Case := [
  fixed "eta-p1" 100 true eta (.p 0),
  fixed "eta-p8" 100 true eta (.p 7),
  fixed "double-p1" 30 true (flat [0,0]) (.p 0),
  atWidth "double-w2" 4 2 false (flat [0,0]) (.p 1),
  fixed "closed-2" 30 true (flat [0,1]) (.p 1),
  fixed "closed-3" 30 true (flat [0,1,2]) (.p 1),
  fixed "closed-4" 8 true (flat [0,1,2,3]) (.p 1),
  fixed "old-free" 100 true constant (.arr (row 1 0) (.p 1)),
  fixed "shared-yes" 100 true twice (arr (arr (q 0) (row 0 0)) (p 0)),
  fixed "shared-no" 100 false twice (arr (arr (q 1) (row 0 0)) (p 0)),
  fixed "fallback" 100 true viaArg (arr (arr (row 1 1) (q 0)) (p 3)),
  fixed "mixed" 40 true viaArg
    (arr (meet (arr top (row 1 1)) (arr (row 1 1) (q 0))) (p 3)),
  fixed "late" 100 true (lam (lam (app (app (var 1) (lam (var 0))) (var 0))))
    (arr (arr (row 1 1) (row 0 0)) (p 0)),
  fixed "symbolic" 60 true inner innerGoal,
  atWidth "symbolic-no" 30 1 false (lam (lam (lam (app (var 2) (lam (app (var 1) (var 0)))))))
    (arr (arr (p 0) (q 0)) (p 2)),
  fixed "self-app" 100 false double (.p 1),
  fixed "unmarked" 200 true eta (arr (row 1 2) (row 1 2)),
  fixed "flip-p16" 100 true eta (flip 15),
  fixed "reverse-3" 20 true eta (rev 3 1),
  fixed "reverse-4" 5 true eta (rev 4 1),
  fixed "reverse-5" 1 true eta (rev 5 1),
  fixed "reverse-6" 1 true eta (rev 6 1),
  fixed "missing-6" 1 false eta (rev 6 1 true),
  fixed "nested-4" 4 true eta (nest 4),
  fixed "overlap-4" 4 false eta (nest 4 true),
  fixed "need-3" 5 true (Decision.Need.term 3) Decision.Need.goal,
  group "direct-1296" (fun A => (Constraint.counterexample A).isNone)
    (fun A => (Matching.counterexample A).isNone),
  group "tables-1296" Constraint.viaChildren Matching.viaChildren,
  trio 1, trio 7]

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
  let which := if old then "constraints" else "matching"
  IO.println s!"{c.name},{iteration},{which},{c.batch},{r},{stop-start}"
  (← IO.getStdout).flush

end MatchBench

def main (args : List String) : IO Unit := do
  let repeats := (args.head?.bind String.toNat?).getD 7
  let labels := args.drop 1
  IO.println "case,round,algorithm,batch,total_yes,elapsed_ns"
  let tests := if labels.contains "double-p2" then [MatchBench.slow] else MatchBench.cases
  for c in tests do
    if labels.isEmpty || labels.contains c.name then
      for i in [:repeats+1] do
        let first := i % 2 == 0
        if labels.contains "--constraints" then MatchBench.timeOne c true i
        else if labels.contains "--matching" then MatchBench.timeOne c false i
        else
          MatchBench.timeOne c first i
          MatchBench.timeOne c (!first) i
