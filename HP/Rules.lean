import HP.Pair
import HP.Negative

namespace HP
open Tm HP.Stream Circuit

/-- Finite judgments and enumeration witnesses are encoded as binary trees.
    A rule may take any finite, ordered list of premises, including the empty list.
    The last argument of 'verify' witnesses membership in the rule set. -/
structure Rules where
  verify : BTree → List BTree → BTree → Bool
  select : Tm → BTree → BTree → Bool

namespace Rules

def encodeList : List BTree → BTree
  | [] => .leaf
  | j::js => .node j (encodeList js)

theorem encodeList_injective : Function.Injective encodeList := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [encodeList]
  | cons a xs ih =>
    rintro (_|⟨b,ys⟩) e
    · cases e
    obtain ⟨rfl,h⟩ := BTree.node.inj e
    rw [ih h]

variable (R : Rules)

/-- The only effectiveness hypotheses concern a *single* witnessed rule instance
    and the target shape. Neither derivability nor proof search is assumed effective. -/
structure Effective where
  localCheck : Tm
  target : Tm
  localClosed : Closed localCheck
  targetClosed : Closed target
  localSpec : ∀ j js w, Steps
    (app (run localCheck (treeCode j) (treeCode (encodeList js))) (treeCode w))
    (flag (R.verify j js w))
  targetSpec : ∀ t j w, Closed t →
    Steps (app (run target (code t) (treeCode j)) (treeCode w)) (flag (R.select t j w))

inductive Derivable : BTree → Prop where
  | infer {j js witness} : R.verify j js witness = true →
      (∀ a ∈ js, Derivable a) → Derivable j

def Typable (t : Tm) := ∃ j w, R.Derivable j ∧ R.select t j w = true

def first : BTree → BTree
  | .leaf => .leaf
  | .node a _ => a

def second : BTree → BTree
  | .leaf => .leaf
  | .node _ b => b

def claim (x : BTree) := first (first x)
def claims : BTree → List BTree
  | .leaf => []
  | .node a b => claim a :: claims b

/- A proof is ((conclusion, witness), forest of subproofs). A forest is
    empty or a pair of a proof and a forest. Check both readings bottom-up. -/
mutual
  def valid : BTree → Bool
    | .leaf => false
    | .node a b => R.verify (first a) (claims b) (second a) && allValid b
  def allValid : BTree → Bool
    | .leaf => true
    | .node a b => valid a && allValid b
end

theorem extract (s : BTree) :
    (R.valid s = true → R.Derivable (claim s)) ∧
    (R.allValid s = true → ∀ j ∈ claims s, R.Derivable j) := by
  induction s with
  | leaf => simp [valid,claims]
  | node a b ha hb =>
    constructor
    · intro h
      rw [valid,Bool.and_eq_true] at h
      exact .infer h.1 (hb.2 h.2)
    · intro h j m
      rw [allValid,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|m
      · exact ha.1 h.1
      · exact hb.2 h.2 _ m

theorem encode_forest (js : List BTree) (h : ∀ j ∈ js, ∃ s, R.valid s = true ∧ claim s = j) :
    ∃ u, R.allValid u = true ∧ claims u = js := by
  induction js with
  | nil => exact ⟨.leaf,rfl,rfl⟩
  | cons j js ih =>
    obtain ⟨s,a,rfl⟩ := h j (by simp)
    obtain ⟨u,b,rfl⟩ := ih (fun k m => h k (by simp [m]))
    exact ⟨.node s u, by simp [allValid,a,b],rfl⟩

theorem certificate (h : R.Derivable j) : ∃ s, R.valid s = true ∧ claim s = j := by
  induction h with
  | @infer j js w a _ ih =>
    obtain ⟨u,b,rfl⟩ := R.encode_forest js ih
    exact ⟨.node (.node j w) u,by simp [valid,first,second,a,b],rfl⟩

def machine : Machine BTree where
  seed := .leaf
  join := .node
  accepts t s := R.valid (first s) = true ∧ R.select t (claim (first s)) (second s) = true

theorem machine_iff : R.machine.Recognizes t ↔ R.Typable t := by
  constructor
  · rintro ⟨s,_,a,b⟩
    exact ⟨_,_,(R.extract (first s)).1 a,b⟩
  · rintro ⟨j,w,h,m⟩
    obtain ⟨s,a,rfl⟩ := R.certificate h
    have all : ∀ u, R.machine.Derives u := by
      intro u
      induction u with
      | leaf => exact .tip
      | node _ _ l r => exact .fork l r
    exact ⟨.node s w,all _,a,m⟩

def dataFields (s : BTree) :=
  pack (treeCode s) (pack (treeCode (first s)) (treeCode (second s)))
def outputs (s : BTree) := pack (treeCode (claim s)) (treeCode (encodeList (claims s)))
def status (s : BTree) := pack (flag (R.valid s)) (flag (R.allValid s))
def summary (s : BTree) := pack (dataFields s) (pack (outputs s) (R.status s))

theorem data_closed (s : BTree) : Closed (dataFields s) :=
  packed (treeCode_closed _) (packed (treeCode_closed _) (treeCode_closed _))
theorem out_closed (s : BTree) : Closed (outputs s) :=
  packed (treeCode_closed _) (treeCode_closed _)
theorem status_closed (s : BTree) : Closed (R.status s) := packed (fc _) (fc _)
theorem summary_closed (s : BTree) : Closed (R.summary s) :=
  packed (data_closed s) (packed (out_closed s) (R.status_closed s))

variable {α : Type} {L U : α → Tm} {s : α → BTree}

structure Fields (L U : α → Tm) (s : α → BTree) : Prop where
  raw : Computes L U (fun a => treeCode (s a))
  one : Computes L U (fun a => treeCode (first (s a)))
  two : Computes L U (fun a => treeCode (second (s a)))
  goal : Computes L U (fun a => treeCode (claim (s a)))
  goals : Computes L U (fun a => treeCode (encodeList (claims (s a))))
  ok : Computes L U (fun a => flag (R.valid (s a)))
  allOk : Computes L U (fun a => flag (R.allValid (s a)))

theorem fields (l : ∀ a, Closed (L a)) (u : Computes L U (fun a => R.summary (s a))) :
    R.Fields L U s := by
  have d := u.first l (fun a => data_closed (s a))
    (fun a => packed (out_closed (s a)) (R.status_closed (s a)))
  have m := u.second l (fun a => data_closed (s a))
    (fun a => packed (out_closed (s a)) (R.status_closed (s a)))
  have o := m.first l (fun a => out_closed (s a)) (fun a => R.status_closed (s a))
  have b := m.second l (fun a => out_closed (s a)) (fun a => R.status_closed (s a))
  have z := d.second l (fun _ => treeCode_closed _)
    (fun _ => packed (treeCode_closed _) (treeCode_closed _))
  exact ⟨d.first l (fun _ => treeCode_closed _) (fun _ => packed (treeCode_closed _) (treeCode_closed _)),
    z.first l (fun _ => treeCode_closed _) (fun _ => treeCode_closed _),
    z.second l (fun _ => treeCode_closed _) (fun _ => treeCode_closed _),
    o.first l (fun _ => treeCode_closed _) (fun _ => treeCode_closed _),
    o.second l (fun _ => treeCode_closed _) (fun _ => treeCode_closed _),
    b.first l (fun _ => fc _) (fun _ => fc _), b.second l (fun _ => fc _) (fun _ => fc _)⟩

/-- The final certificate pairs a proof with a witness for target membership. -/
def record (s : BTree) := pack (R.summary s) (R.summary (first s))
theorem record_closed (s : BTree) : Closed (R.record s) :=
  packed (R.summary_closed _) (R.summary_closed _)

theorem combine (E : R.Effective) :
    Computes (fun a : BTree × BTree => R.record a.1) (fun a => R.record a.2)
      (fun a => R.record (.node a.1 a.2)) := by
  let L := fun a : BTree × BTree => R.record a.1
  let U := fun a : BTree × BTree => R.record a.2
  have cl : ∀ a, Closed (L a) := fun _ => R.record_closed _
  have xa : Computes L U (fun a => R.summary a.1) :=
    (left cl).first cl (fun _ => R.summary_closed _) (fun _ => R.summary_closed _)
  have ya : Computes L U (fun a => R.summary a.2) :=
    right.first cl (fun _ => R.summary_closed _) (fun _ => R.summary_closed _)
  have x : R.Fields L U Prod.fst := R.fields cl xa
  have y : R.Fields L U Prod.snd := R.fields cl ya
  have raw := ((const node_closed).use x.raw cl).use y.raw cl
  have cs := ((const node_closed).use x.goal cl).use y.goals cl
  have test := (((const E.localClosed).use x.one cl).use y.goals cl).use x.two cl
  have ok : Computes L U (fun a => flag (R.verify (first a.1) (claims a.2) (second a.1))) :=
    test.thenSteps (fun _ => E.localSpec _ _ _)
  refine Computes.mk ?_ xa cl
  exact (raw.mk (x.raw.mk y.raw cl) cl).mk
    ((x.one.mk cs cl).mk ((ok.and y.allOk cl).mk (x.ok.and y.allOk cl) cl) cl) cl

theorem observe (E : R.Effective) :
    Computes (fun a : {t : Tm // Closed t} × BTree => code a.1.val)
      (fun a => R.record a.2)
      (fun a => flag (R.valid (first a.2) && R.select a.1.val (claim (first a.2)) (second a.2))) := by
  let L := fun a : {t : Tm // Closed t} × BTree => code a.1.val
  let U := fun a : {t : Tm // Closed t} × BTree => R.record a.2
  have cl : ∀ a, Closed (L a) := fun _ => code_closed _
  have x : R.Fields L U Prod.snd := R.fields cl
    (right.first cl (fun _ => R.summary_closed _) (fun _ => R.summary_closed _))
  have y : R.Fields L U (fun a => first a.2) := R.fields cl
    (right.second cl (fun _ => R.summary_closed _) (fun _ => R.summary_closed _))
  have test := (((const E.targetClosed).use (left cl) cl).use y.goal cl).use x.two cl
  exact y.ok.and (test.thenSteps (fun a => E.targetSpec _ _ _ a.1.property)) cl

theorem enumerable (E : R.Effective) : EnumerableOn Closed R.Typable := by
  obtain ⟨f,cf,pf⟩ := R.combine E
  obtain ⟨g,cg,pg⟩ := R.observe E
  have w : R.machine.Effective code :=
    ⟨R.record,f,g,R.record_closed,cf,cg,fun a b => pf (a,b),
      fun t a h => ⟨_,pg (⟨t,h⟩,a),(Bool.and_eq_true _ _).to_iff⟩⟩
  have e := Machine.enumerable w
  have eq : R.machine.Recognizes = R.Typable := funext (fun _ => propext R.machine_iff)
  rwa [eq] at e

/-- Arbitrary finite arities, arbitrary rule witnesses, arbitrary effective
    shape selection. No assumption about an enumerator of derivations. -/
theorem obstruction (E : R.Effective) :
    ¬ (∀ t, Closed t → (R.Typable t ↔ Hereditary t)) :=
  fun e => not_enumerable_on_closed e (R.enumerable E)

theorem fixed_type {Context TypeCode : Type} (E : R.Effective)
    (typing : Context → Tm → TypeCode → Prop) (A : TypeCode)
    (target : ∀ t, Closed t → (R.Typable t ↔ ∃ Γ, typing Γ t A)) :
    ¬ (∀ t, Closed t → ((∃ Γ, typing Γ t A) ↔ Hereditary t)) :=
  fun h => R.obstruction E (fun t g => (target t g).trans (h t g))

end Rules
end HP
