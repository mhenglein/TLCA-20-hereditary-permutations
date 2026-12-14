import HP
import Lean
open HP HP.Marker

/-! Executable regressions. The universal statements are in Audit.lean. -/
namespace FamilySamples

-- F(i) means p_(i+1) → Ω. The identity forces the demanded arrow
-- to occur among the three supplied arrows. A second lambda always passes.
def F (a b : Nat) := Template.arr (.p ⟨0,[a,b]⟩) .top
def trap := Template.arr (.meet (F 0 1) (.meet (F 1 0) (F 0 2))) (F 1 1)

def grid (n : Nat) := (List.range n).flatMap fun x => (List.range n).map fun y => [x,y]

-- All four naive truncations pass, including the collision x=y=1.
#guard (grid 2).all fun xs => Matching.viaChildren (trap.eval xs)
#guard trap.tests == [[0,0],[0,1],[1,0],[3,1]]
#guard Marker.failure [trap] == some ⟨⟨trap,[3,1]⟩,Decision.identity⟩
#guard !Matching.viaChildren (trap.eval [1,2])
#guard (grid 8).all fun xs =>
  let A := trap.eval xs
  let expected := match xs with
    | [x,y] => x == 0 || y == 0 || x == y
    | _ => false
  Matching.viaChildren A == expected &&
    (Marker.counterexample A == Matching.counterexample A) &&
    ((Marker.counterexample A).isNone == expected)

-- A high-index merge can repair a failing identity check.
def split := Ty.arr (.arr (.p 10) .top) (.arr (.p 11) .top)
#guard Matching.counterexample split == some Decision.identity
#guard Matching.viaChildren (Marker.rename (fun j => if j = 11 then 10 else j) split)

-- The worked shape example uses a marker under two arrows.
-- A variable and a nontrivial lambda take different alternatives.
def W (D : Template) := Template.arr D (.arr .top .top)
def byShape (d : Form) := Template.arr (.meet (W (.p d)) (W (.arr .top .top))) (W (.p d))
def hidden := byShape ⟨0,[1]⟩
def exposed := Template.p ⟨1,[2]⟩
#guard hidden.tests == [[0],[1],[2]]
#guard (List.range 8).all fun i => hidden.eval [i] == Joint.choice i &&
  Matching.viaChildren (hidden.eval [i])
#guard Marker.classify [hidden] == .extra 0
#guard Marker.classify [hidden,exposed] == .exact
#guard Marker.classify [exposed,hidden,trap,trap] ==
  .missed ⟨⟨trap,[3,1]⟩,Decision.identity⟩
#guard Marker.classify [byShape ⟨10^12,[1]⟩] == .extra 0

-- Compare every coordinate on a grid with the finite representatives.
-- This replay uses only arithmetic on the forms, without type inference.
def casesOf : List Form :=
  [⟨1,[2,3]⟩,⟨2,[3,0]⟩,⟨2,[3,0]⟩,⟨15,[]⟩,⟨7,[0,2]⟩,⟨1,[1]⟩,⟨11,[0,0]⟩]

def agrees (s : Nat) (ps : List Form) (ys xs : Args) : Bool :=
  ps.all fun p =>
    let v := p.eval ys
    let w := p.eval xs
    (v == w || (s ≤ v && s ≤ w)) && (ps.all fun q => v != q.eval ys || w == q.eval xs)

#guard (List.range 6).all fun s =>
  let ys := samples s 2 casesOf
  ys.length == (s+1)^2 && (grid 16).all fun xs => ys.any fun y => agrees s casesOf y xs

#eval (Marker.failure [trap]).map fun w => (w.point.args,w.term)
#eval Marker.classify [hidden,exposed]
#eval Marker.classify [hidden]

end FamilySamples

-- Also cover auxiliary definitions and private declarations in the new
-- modules. Earlier results elsewhere may still depend on classical choice.
open Lean in
run_cmd do
  let modules := [`HP.MarkerExample,`HP.MarkerTransfer,`HP.MarkerNames,`HP.MarkerCut,
    `HP.Templates,`HP.Affine,`HP.TemplateExact,`HP.Quick]
  let env ← getEnv
  let mut count := 0
  let mut seen := 0
  for name in env.header.moduleNames, md in env.header.moduleData do
    if modules.contains name then
      seen := seen + 1
      for c in md.constNames do
        for dep in (← collectAxioms c) do
          unless [`propext, `Quot.sound].contains dep do
            throwError "unexpected dependency in {c}: {dep}"
        count := count + 1
  unless seen == modules.length do throwError "Missing family modules"
  IO.println s!"Checked {count} declarations across {seen} modules"
