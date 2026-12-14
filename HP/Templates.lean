import HP.Affine
import HP.MarkerNames

/-! Universal coverage for a finite union of templates. A parameter
vector is shared by every marker occurrence in a template. -/
namespace HP.Marker
open Decision Fixed

inductive Template where
  | top
  | q (k : Nat)
  | p (form : Form)
  | meet (a b : Template)
  | arr (a b : Template)
  deriving DecidableEq, Repr

namespace Template

def eval : Template → Args → Ty
  | .top, _ => .top
  | .q k, _ => .q k
  | .p d, xs => .p (d.eval xs)
  | .arr A B, xs => .arr (A.eval xs) (B.eval xs)
  | .meet A B, xs => .meet (A.eval xs) (B.eval xs)

def forms : Template → List Form
  | .p d => [d]
  | .arr A B | .meet A B => A.forms ++ B.forms
  | _ => []

def arity : Template → Nat
  | .p d => d.coeffs.length
  | .arr A B | .meet A B => max A.arity B.arity
  | _ => 0

def depth (P : Template) := span (P.eval [])

theorem span_eval (P : Template) (xs : Args) : span (P.eval xs) = P.depth := by
  unfold depth
  induction P <;> simp_all [eval,span]

theorem map_eval (P : Template) (h : ∀ d ∈ P.forms, f (d.eval ys) = d.eval xs) :
    rename f (P.eval ys) = P.eval xs := by
  induction P with
  | top | q => rfl
  | p d => exact congrArg Ty.p (h _ List.mem_cons_self)
  | arr A B a b | meet A B a b =>
    rw [eval,eval,rename,a (fun _ i => h _ (List.mem_append_left _ i)),
      b (fun _ i => h _ (List.mem_append_right _ i))]

def cutoff (P : Template) := P.depth - 1

def tests (P : Template) := samples P.cutoff P.arity P.forms

theorem tests_size (P : Template) : P.tests.length = (P.cutoff+1)^P.arity := sample_count ..

theorem finite_iff (P : Template) :
    (∀ ys ∈ P.tests, Covers (P.eval ys)) ↔
    ∀ xs : Args, xs.length = P.arity → Covers (P.eval xs) := by
  constructor
  · intro h xs l
    obtain ⟨ys,m,r⟩ := sample_exists P.cutoff P.forms xs
    rw [l] at m
    obtain ⟨f,a,b⟩ := r.extend
    rw [← P.map_eval b]
    exact covers_rename (by rw [span_eval]; exact a) (h ys m)
  · exact fun h ys m => h ys (sample_length m)

end Template

def Member (ps : List Template) (A : Ty) :=
  ∃ P ∈ ps, ∃ xs : Args, xs.length = P.arity ∧ A = P.eval xs

def Covered (ps : List Template) := ∀ A, Member ps A → Covers A

structure Point where
  pattern : Template
  args : Args
  deriving DecidableEq, Repr

def Point.target (u : Point) := u.pattern.eval u.args

def points (ps : List Template) :=
  ps.flatMap fun p => p.tests.map (Point.mk p)

theorem point_mem (m : u ∈ points ps) : u.pattern ∈ ps ∧ u.args ∈ u.pattern.tests := by
  obtain ⟨p,h,e⟩ := List.mem_flatMap.mp m
  obtain ⟨xs,i,rfl⟩ := List.mem_map.mp e
  exact ⟨h,i⟩

theorem member_of_point (m : u ∈ points ps) : Member ps u.target :=
  ⟨u.pattern,(point_mem m).1,u.args,sample_length (point_mem m).2,rfl⟩

theorem points_iff (ps : List Template) :
    (∀ u ∈ points ps, Covers u.target) ↔ Covered ps := by
  constructor
  · rintro h _ ⟨P,m,xs,l,rfl⟩
    apply P.finite_iff.mp _ xs l
    exact fun ys i => h ⟨P,ys⟩ (List.mem_flatMap.mpr ⟨P,m,List.mem_map_of_mem i⟩)
  · exact fun h u m => h _ (member_of_point m)

/-- The executable search streams the tuples. The list above specifies
the first failing instance, including when several templates overlap. -/
def visit (s : Nat) : Nat → List Form → (Args → Option α) → Option α
  | 0, _, g => g []
  | n+1, ps, g =>
    ((List.range s).findSome? fun x =>
      visit s n (ps.map (Form.plug x)) (fun xs => g (x::xs))).orElse fun _ =>
    visit s n (ps.map Form.rest) (fun ys => g (high s ps ys :: ys))

theorem find_flat (xs : List α) (f : α → List β) (g : β → Option γ) :
    (xs.flatMap f).findSome? g = xs.findSome? (fun x => (f x).findSome? g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.findSome?_append,List.findSome?_cons,ih]
    cases (f x).findSome? g <;> rfl

theorem visit_eq (s n : Nat) (ps : List Form) (g : Args → Option α) :
    visit s n ps g = (samples s n ps).findSome? g := by
  induction n generalizing ps g with
  | zero => rw [samples,List.findSome?_singleton]; rfl
  | succ n ih =>
    simp only [visit,samples,List.findSome?_append,find_flat,List.findSome?_map,ih,
      Function.comp_def]
    cases (List.range s).findSome? (fun x =>
      (samples s n (ps.map (Form.plug x))).findSome? (fun xs => g (x::xs))) <;> rfl

structure Failure where
  point : Point
  term : Tm
  deriving DecidableEq, Repr

/-- Tables can certify success without visiting the whole tree basis.
On failure ask for the first tree in the original direct order. -/
def probe (u : Point) : Option Failure :=
  let A := compact u.target
  if Quick.viaChildren A then none
  else (Quick.counterexample A).map (Failure.mk u)

theorem probe_eq (u : Point) :
    probe u = (Matching.counterexample u.target).map (Failure.mk u) := by
  simp only [probe,Quick.viaChildren_same,Quick.counterexample_same,compact_same]
  split
  · rename_i e
    have a := Matching.counterexample_iff.mpr (Matching.viaChildren_iff.mp e)
    rw [compact_same] at a
    rw [a]; rfl
  · rfl

theorem probe_none (u : Point) : probe u = none ↔ Covers u.target := by
  rw [probe_eq,Option.map_eq_none_iff,Matching.counterexample_iff]
  rfl

def failure (ps : List Template) : Option Failure :=
  ps.findSome? fun p =>
    visit p.cutoff p.arity p.forms (fun xs => probe ⟨p,xs⟩)

theorem failure_eq (ps : List Template) : failure ps = (points ps).findSome? probe := by
  simp only [failure,points,find_flat,List.findSome?_map,Template.tests,visit_eq,Function.comp_def]

theorem failure_iff : failure ps = none ↔ Covered ps := by
  rw [failure_eq,List.findSome?_eq_none_iff,← points_iff]
  simp only [probe_none]

theorem failure_first (h : failure ps = some w) :
    ∃ before after, points ps = before ++ w.point :: after ∧
      (∀ u ∈ before, Covers u.target) ∧
      Matching.counterexample w.point.target = some w.term := by
  rw [failure_eq] at h
  obtain ⟨pre,u,post,e,v,a⟩ := List.findSome?_eq_some_iff.mp h
  rw [probe_eq] at v
  obtain ⟨t,b,rfl⟩ := Option.map_eq_some_iff.mp v
  exact ⟨pre,post,e,fun z i => (probe_none z).mp (a z i),b⟩

theorem failure_some (h : failure ps = some w) :
    Member ps w.point.target ∧ Counter w.point.target w.term ∧ Normal w.term ∧
    ∃ u, w.term = .lam u ∧ TreeAt (span w.point.target) (span w.point.target) 0 u := by
  obtain ⟨pre,post,e,_,b⟩ := failure_first h
  have m : w.point ∈ points ps := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
  exact ⟨member_of_point m,Matching.counterexample_some b⟩

def covers (ps : List Template) := (failure ps).isNone

theorem covers_iff : covers ps = true ↔
    ∀ t, Closed t → Hereditary t → Family.AcceptsAll (Member ps) t := by
  rw [covers,Option.isNone_iff_eq_none,failure_iff]
  exact ⟨fun h t c g A a => h A a t c g,fun h A a t c g => h t c g A a⟩

def decideCoverage (ps : List Template) :
    Decidable (∀ t, Closed t → Hereditary t → Family.AcceptsAll (Member ps) t) :=
  decidable_of_iff (covers ps = true) covers_iff

end HP.Marker
