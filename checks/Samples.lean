import HP
open HP HP.Decision HP.Tm

/-! Finite regression checks. These are additional tests, separate from
    the kernel proof of correctness. Fully materialize the small trees
    so we can compare the streaming search to an exhaustive pass. -/
namespace Sample

def tuples (sets : List (List Tm)) : List (List Tm) :=
  sets.foldr (fun xs yss => xs.flatMap fun x => yss.map (List.cons x)) [[]]

def samples : Nat → Nat → List Tm
  | 0, i => [var i]
  | n+1, i => cap i (n+1) :: ((List.range (n+1)).flatMap fun m =>
      (orders m (List.range m)).flatMap fun xs =>
        (tuples (xs.map (samples n))).map (branch i m))

-- 4 atoms, 16 one-arrow types, 16 intersections, then every arrow
-- between two members of this 36-element set.
def atoms : List Ty := [.top,.q 0,.p 0,.p 1]
def pool := atoms ++ atoms.flatMap fun x =>
  (atoms.map (Ty.arr x)) ++ (atoms.map (Ty.meet x))
def targets := pool.flatMap fun x => pool.map (Ty.arr x)
def expected (A : Ty) := (samples (span A) 0).all (fun u => root u A)
def tag : Answer → Nat
  | .yes => 1
  | .no _ => 2
  | .unsupported => 3
def counts (f : Ty → Answer) := ([1,2,3] : List Nat).map fun c =>
  (targets.filter (fun A => tag (f A) == c)).length
def agrees (A : Ty) : Bool :=
  if supported A then tag (solve A) == tag (classify A) &&
    (expected A == (classify A == .yes))
  else classify A == .unsupported

-- Counts are in the order yes, no, unsupported.
#guard targets.eraseDups.length == 1296
#guard counts classify == [67,701,528]
#guard counts solve == [76,1220,0]
#guard targets.all agrees
#guard solve (let X := Ty.arr (.p 1) (.arr .top .top); .arr X X) == .unsupported
#eval (List.range 4).map fun n => (samples n 0).length
#eval (List.range 4).all fun n => (samples n 0).all fun t =>
  walk n 0 (fun u => if t == u then some u else none) == some t
#eval targets.length
#eval counts classify
#eval counts solve
#eval targets.all agrees

-- At each of six deep marker levels, compare four questions. In order,
-- the new solver uses the positive-intersection theorem twice, the
-- arbitrary-argument test once and leaves a negative meet unresolved.
open HP.Uniform
def deeper (i : Nat) : List Ty :=
  let B := two (.p (i+1))
  let E := two .top
  let G := two (.arr (.p (i+1)) .top)
  [.arr B B, .arr G G, .arr (.meet B E) B, .arr (.meet G (.q 9)) G]

def extension (i : Nat) : Bool :=
  let goals := deeper i
  goals.all (fun a => solve a == .unsupported) &&
  goals.map available == [true,true,true,false] &&
  goals.map (fun a => tag (resolve 0 a)) == [2,1,1,3]

#guard (List.range 6).all extension
#guard targets.all (fun A => tag (resolve 0 A) == tag (solve A))
#eval (List.range 6).all extension
#eval targets.all (fun A => tag (resolve 0 A) == tag (solve A))

-- Preserve the previous program's limits and test the joint decision.
def byShape := let B := two (.p 1); Ty.arr (.meet B (two (.arr .top .top))) B
#guard !available byShape && !ignores byShape
#guard resolve 0 byShape == .unsupported
#guard resolve 1 byShape == .unsupported

#guard Joint.assess byShape == some true

def jointExamples (i : Nat) :=
  (deeper i).map Joint.assess == [some false,some true,some true,some true] &&
  Joint.assess (Joint.choice (i+1)) == some true

#guard (List.range 6).all jointExamples
#eval (List.range 6).all jointExamples

-- Compare the two unrestricted algorithms with the earlier decision
-- on the complete test pool. Compare both verdicts.
def compareAll (A : Ty) : Bool :=
  let yes := solve A == .yes
  Deep.viaChildren A == yes && (Deep.counterexample A).isNone == yes

#guard targets.all compareAll
#eval targets.all compareAll

-- Compare the actual counterexample term, including its order.
def sameResult (A : Ty) : Bool :=
  Constraint.viaChildren A == Deep.viaChildren A &&
    Constraint.counterexample A == Deep.counterexample A

#guard targets.all sameResult
#eval targets.all sameResult

-- Exact trees and both decisions, now with matching enabled.
def compareMatching (A : Ty) : Bool :=
  Matching.viaChildren A == Constraint.viaChildren A &&
    Matching.counterexample A == Constraint.counterexample A

#guard targets.all compareMatching
#eval targets.all compareMatching

-- Repeated and permuted indices at two successive observation levels.
-- Include nested nodes, unobservable children and widths zero to two.
def shapes := [var 0,var 1,branch 0 1 [var 0],branch 1 1 [var 0],
  branch 0 1 [var 1],branch 0 2 [var 0,var 0]]
def probes := shapes.flatMap fun a => shapes.map fun b => lam (branch 0 2 [a,b])
def compareTrials (t : Tm) : Bool :=
  (List.range 3).all fun w => (List.range 2).all fun d =>
    Matching.trial w t (.p d) == Constraint.trial w t (.p d)

#guard probes.all compareTrials
#eval probes.all compareTrials

-- The optional shortcuts preserve the first term, including on the
-- deeper arrows that have to continue past the identity.
def compareQuick (A : Ty) : Bool :=
  Quick.counterexample A == Matching.counterexample A &&
    Quick.viaChildren A == Matching.viaChildren A &&
    Marker.counterexample A == Matching.counterexample A

def laterFail := Ty.arr (two (.q 0)) (two (.q 0))
def laterPass := Ty.arr (.meet (two (.q 0)) (two .top)) (two (.q 0))
#guard targets.all compareQuick
#guard [laterFail,laterPass,.meet .top (.p 10),.q 0].all compareQuick
#guard Quick.counterexample laterFail == some (lam (branch 0 1 [cap 0 3]))
#guard Quick.viaChildren laterPass
#eval targets.all compareQuick

end Sample
