import HP.Compile
import HP.Rules

namespace HP.Turing
open Tm HP.Stream Circuit

theorem to_witness (T : Table) : ∃ u, Closed u ∧ ∀ t,
    TotalOn u (code t) ∧ (Halts T (enc t) ↔ Accepts u (code t)) := by
  obtain ⟨u,c,p⟩ := bounded T
  refine ⟨u,c,?_⟩
  intro t
  refine ⟨fun n => ⟨_,p _ _⟩,?_⟩
  have e (n : Nat) : Answers (run u (code t) (numeral n)) (halted T (execute T (enc t) n) = true) :=
    ⟨_,p _ _,Iff.rfl⟩
  exact exists_congr (fun n => (e n).true_iff.symm)

theorem recognizable_re (h : Recognizable P) : RE P := by
  obtain ⟨T,p⟩ := h
  obtain ⟨u,c,h⟩ := to_witness T
  exact ⟨u,c,fun t _ => ⟨(h t).1,(p t).trans (h t).2⟩⟩

theorem no_recognizer (T : Table) :
    ¬ (∀ t, Closed t → (Halts T (enc t) ↔ Hereditary t)) := by
  intro p
  obtain ⟨u,c,h⟩ := to_witness T
  exact not_enumerable_on_closed (P := Hereditary) (fun _ _ => Iff.rfl)
    ⟨u,c,fun t g => ⟨(h t).1,(p t g).symm.trans (h t).2⟩⟩

theorem not_recognizable : ¬ Recognizable Hereditary := fun h => not_re (recognizable_re h)
theorem not_recognizable_closed : ¬ Recognizable TLCA := fun h => tlca_not_re (recognizable_re h)

theorem stable_halt (T : Table) (h : halted T (execute T t k) = true) (le : k ≤ n) :
    halted T (execute T t n) = true := by
  induction le with
  | refl => exact h
  | @step m _ ih =>
    have v : T[(execute T t m).pc]? = none := Option.isNone_iff_eq_none.mp ih
    rw [execute,step,v]
    exact ih

/-- An enumerated language of judgments, enumerated finite rule instances
    and an enumerated target relation. None of the machines need be total. -/
structure Presentation where
  language : Table
  rules : Table
  goal : Table

namespace Presentation
variable (S : Presentation)

def allowed (j : BTree) (ps : List BTree) :=
  Halts S.language j ∧ Halts S.rules (.node j (Rules.encodeList ps))

inductive Proves : BTree → Prop where
  | infer {j ps} : S.allowed j ps → (∀ a ∈ ps, Proves a) → Proves j

def Typable (t : Tm) :=
  ∃ j, S.Proves j ∧ Halts S.goal (.node (enc t) j)

def check (T : Table) (t w : BTree) := halted T (execute T t (fuel w))

def witnessed : Rules where
  verify j ps w := check S.language j w && check S.rules (.node j (Rules.encodeList ps)) w
  select t j w := check S.goal (.node (enc t) j) w

theorem allowed_iff : S.allowed j ps ↔ ∃ w, S.witnessed.verify j ps w = true := by
  constructor
  · rintro ⟨⟨m,x⟩,⟨n,y⟩⟩
    refine ⟨natTree (max m n),?_⟩
    simp only [witnessed,check,fuel_nat,Bool.and_eq_true]
    exact ⟨stable_halt _ x (by omega),stable_halt _ y (by omega)⟩
  · rintro ⟨w,h⟩
    have p := Bool.and_eq_true_iff.mp h
    exact ⟨⟨_,p.1⟩,⟨_,p.2⟩⟩

theorem derivation_iff : S.Proves j ↔ S.witnessed.Derivable j := by
  constructor
  · intro h
    induction h with
    | infer a _ ih =>
      obtain ⟨w,e⟩ := S.allowed_iff.mp a
      exact .infer e ih
  · intro h
    induction h with
    | infer v _ ih => exact .infer (S.allowed_iff.mpr ⟨_,v⟩) ih

theorem typable_iff : S.Typable t ↔ S.witnessed.Typable t := by
  constructor
  · rintro ⟨j,h,n,g⟩
    refine ⟨j,natTree n,S.derivation_iff.mp h,?_⟩
    simpa only [witnessed,check,fuel_nat] using g
  · rintro ⟨j,w,h,g⟩
    exact ⟨j,S.derivation_iff.mpr h,fuel w,g⟩

/-- Combine two bounded simulations at the same witness. The first argument
    program checks the conclusion's syntax. The second sees the pair of inputs. -/
def combineTests (f g : Tm) :=
  lam (lam (lam (both (run f (var 2) (ticks (var 0)))
    (run g (run node (var 2) (var 1)) (ticks (var 0))))))

theorem tests_closed (a : Closed f) (b : Closed g) : Closed (combineTests f g) := by
  simp [Closed,combineTests,both,run,Scoped,ticks,flag,a.scoped,b.scoped,
    node_closed.scoped,tick_closed.scoped,(numeral_closed 0).scoped]

theorem tests_eval (cf : Closed f) (cg : Closed g) (x y w : BTree) :
    Steps (app (run (combineTests f g) (treeCode x) (treeCode y)) (treeCode w))
      (both (run f (treeCode x) (numeral (fuel w)))
        (run g (treeCode (.node x y)) (numeral (fuel w)))) := by
  have a := treeCode_closed x
  have b := treeCode_closed y
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  simp only [inst,sub,up,push_zero,push_succ,ren,both,run,ticks,cf.sub_eq,cg.sub_eq,
    node_closed.sub_eq,tick_closed.sub_eq,(numeral_closed 0).sub_eq,(fc false).sub_eq,a.ren_eq]
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,cf.sub_eq,cg.sub_eq,node_closed.sub_eq,
    tick_closed.sub_eq,(numeral_closed 0).sub_eq,(fc false).sub_eq,a.sub_eq,b.ren_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,cf.sub_eq,cg.sub_eq,node_closed.sub_eq,
    tick_closed.sub_eq,(numeral_closed 0).sub_eq,(fc false).sub_eq,a.sub_eq,b.sub_eq]
  exact ((to_fuel w).right.app (to_fuel w).right).left

def always := lam (lam (flag true))

/-- Every r.e. presentation in the tape model yields the local programs
    that the proof search construction needs. -/
theorem effective : Nonempty S.witnessed.Effective := by
  obtain ⟨f,a,p⟩ := bounded S.language
  obtain ⟨g,b,q⟩ := bounded S.rules
  obtain ⟨r,c,h⟩ := bounded S.goal
  have yes : Closed always := (fc true).scoped 2
  refine ⟨combineTests f g,combineTests always r,tests_closed a b,tests_closed yes c,?_,?_⟩
  · intro j js w
    apply Steps.trans (tests_eval a b j (Rules.encodeList js) w)
    apply Steps.trans (((p _ _).app (q _ _)).left)
    exact bool_and _ _
  · intro t j w _
    apply Steps.trans (tests_eval yes c (enc t) j w)
    have u : Steps (run always (treeCode (enc t)) (numeral (fuel w))) (flag true) :=
      Steps.trans (Steps.left Steps.beta) Steps.beta
    apply Steps.trans ((u.app (h _ _)).left)
    exact leaf_eval _ _ (fc _)

theorem enumerable : EnumerableOn Closed S.Typable := by
  obtain ⟨e⟩ := S.effective
  have eq : S.Typable = S.witnessed.Typable := funext (fun _ => propext S.typable_iff)
  rw [eq]
  exact S.witnessed.enumerable e

theorem obstruction : ¬ (∀ t, Closed t → (S.Typable t ↔ Hereditary t)) :=
  fun e => not_enumerable_on_closed e S.enumerable

theorem fixed_type {Context TypeCode : Type}
    (typing : Context → Tm → TypeCode → Prop) (A : TypeCode)
    (target : ∀ t, Closed t → (S.Typable t ↔ ∃ Γ, typing Γ t A)) :
    ¬ (∀ t, Closed t → ((∃ Γ, typing Γ t A) ↔ Hereditary t)) :=
  fun h => S.obstruction (fun t g => (target t g).trans (h t g))

end Presentation
end HP.Turing
