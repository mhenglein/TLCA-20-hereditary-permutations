import HP.Quick

/-! Measure the two small scans in Lean's evaluator. Group by predicted
    first failure, then check every prediction before starting the clock. -/
open HP HP.Decision HP.Tm

namespace ScanProfile

def atoms : List Ty := [.top,.q 0,.p 0,.p 1]
def pool := atoms ++ atoms.flatMap fun x =>
  (atoms.map (Ty.arr x)) ++ (atoms.map (Ty.meet x))
def targets := pool.flatMap fun x => pool.map (Ty.arr x)

-- Specific to this pool. No call to a coverage procedure or to supply.
def predicted : Ty → Option Tm
  | .arr _ .top | .arr _ (.meet .top .top) => none
  | .arr X (.arr B .top) => if X = .arr B .top then none else some identity
  | A => some (lam (cap 0 (span A)))

def cohort (A : Ty) : String :=
  match predicted A with
  | none => "covered"
  | some t => if t = identity then "identity" else "cap"

structure Method where
  name : String
  direct : Ty → Option Tm
  tables : Ty → Bool

def c : Method := ⟨"constraints", Constraint.counterexample, Constraint.viaChildren⟩
def m : Method := ⟨"matching", Matching.counterexample, Matching.viaChildren⟩
def q : Method := ⟨"quick", Quick.counterexample, Quick.viaChildren⟩

-- The span-two root scan has three unary cases after the variable.
def unary : List Tm := [cap 0 2, var 0, cap 0 1] |>.map fun u => lam (branch 0 1 [u])

def checkPath (A : Ty) : Bool :=
  let ok := cohort A != "cap"
  let yes := (predicted A).isNone
  (Deep.capTest A == ok) &&
    (!ok || ((Constraint.trial 1 identity A == yes) && (Matching.trial 1 identity A == yes))) &&
    (!yes || span A != 2 || unary.all fun t => Constraint.trial 1 t A && Matching.trial 1 t A)

def preflight : IO Unit := do
  unless targets.eraseDups.length == 1296 && targets.length == 1296 &&
      (targets.filter fun A => (predicted A).isNone && span A == 2).length == 36 do
    throw (IO.userError "Unexpected target pool")
  for A in targets do
    unless checkPath A do throw (IO.userError s!"Unexpected trial result on {repr A}")
    for f in [c,m,q] do
      unless f.direct A == predicted A && f.tables A == (predicted A).isNone do
        throw (IO.userError s!"{f.name} disagreed on {repr A}")

-- All permutations, so each method occurs equally often in each position.
def order (i : Nat) : List Method :=
  match i % 6 with
  | 0 => [c,m,q]
  | 1 => [q,m,c]
  | 2 => [m,q,c]
  | 3 => [c,q,m]
  | 4 => [q,c,m]
  | _ => [m,c,q]

@[noinline] def count (xs : List Ty) (test : Ty → Bool) : Nat :=
  xs.foldl (fun n A => n + (test A).toNat) 0

def measure (xs : List Ty) (group : String) (tables : Bool) (i : Nat) (f : Method) : IO Unit := do
  let batch := (if tables then 4 else 1) * (if xs.length < 200 then 4 else 1)
  let test := if tables then f.tables else fun A => (f.direct A).isNone
  let mut total := 0
  let start ← IO.monoNanosNow
  for _ in [:batch] do
    total := total + count xs test
  let stop ← IO.monoNanosNow
  let scan := if tables then "tables" else "direct"
  let expected := if group == "all" || group == "covered" then 76 else 0
  unless total == expected * batch do
    throw (IO.userError s!"{scan}/{group}/{f.name} returned {total}")
  IO.println s!"{scan},{group},{xs.length},{i},{f.name},{batch},{total},{stop-start}"

end ScanProfile

open ScanProfile

def main : IO Unit := do
  preflight
  IO.println "scan,group,targets,round,algorithm,batch,total_yes,elapsed_ns"
  for group in ["all","cap","identity","covered"] do
    let xs := if group == "all" then targets else targets.filter fun A => cohort A == group
    for tables in [false,true] do
      for i in [:13] do
        for f in order i do
          measure xs group tables i f
      (← IO.getStdout).flush
