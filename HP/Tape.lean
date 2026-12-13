import HP.Pair
import HP.Quote

namespace HP.Turing
open Tm HP.Stream Circuit

/-- One two-way infinite binary tape. False is blank. The two finite lists
    start at the nearest left cell and the current cell, respectively. -/
structure Config where
  pc : Nat
  before : List Bool
  after : List Bool

structure Action where
  next : Nat
  write : Bool
  moveRight : Bool

abbrev Instruction := Action × Action

/-- The starting state is zero. A missing row halts. Each row has two actions
    in false/true order. There is no unbounded data in the finite control. -/
abbrev Table := List Instruction

def read : List Bool → Bool
  | [] => false
  | b::_ => b

def move (c : Config) (a : Action) : Config :=
  if a.moveRight then ⟨a.next, a.write::c.before, c.after.tail⟩
  else ⟨a.next, c.before.tail, read c.before :: a.write :: c.after.tail⟩

def step (T : Table) (c : Config) : Config :=
  match T[c.pc]? with
  | none => c
  | some row => move c (if read c.after then row.2 else row.1)

def halted (T : Table) (c : Config) := T[c.pc]?.isNone

def word : BTree → List Bool
  | .leaf => [true]
  | .node l r => false :: (word l ++ word r)

theorem word_prefix {t u : BTree} {xs ys : List Bool}
    (e : word t ++ xs = word u ++ ys) : t = u ∧ xs = ys := by
  induction t generalizing u xs ys with
  | leaf => cases u <;> simp_all [word]
  | node a b ih jh =>
    cases u with
    | leaf => simp [word] at e
    | node c d =>
      simp only [word,List.cons_append,List.cons.injEq,List.append_assoc] at e
      obtain ⟨rfl,q⟩ := ih e.2
      obtain ⟨rfl,rfl⟩ := jh q
      exact ⟨rfl,rfl⟩

theorem word_injective : Function.Injective word := by
  intro t u e
  exact (word_prefix (t := t) (u := u) (xs := []) (ys := []) (by simp [e])).1

/-- Even extra blank cells at the end cannot confuse two syntax codes. -/
theorem input_injective {t u : Tm} {xs ys : List Bool}
    (e : word (enc t) ++ xs = word (enc u) ++ ys) : t = u :=
  enc_inj (word_prefix e).1

def start (t : BTree) : Config := ⟨0,[],word t⟩
def execute (T : Table) (t : BTree) : Nat → Config
  | 0 => start t
  | n+1 => step T (execute T t n)

def Halts (T : Table) (x : BTree) := ∃ k, halted T (execute T x k) = true

/-- Turing recognizability by halting on the prefix-coded de Bruijn input. -/
def Recognizable (P : Tm → Prop) := ∃ T : Table, ∀ t, P t ↔ Halts T (enc t)

/- Scott lists for the two halves of the tape. -/
def cell := lam (lam (lam (lam (run (var 0) (var 3) (var 2)))))
def tape : List Bool → Tm
  | [] => flag true
  | b::bs => run cell (flag b) (tape bs)

theorem cell_closed : Closed cell := by simp [Closed,cell,run,Scoped]

theorem tape_closed (bs : List Bool) : Closed (tape bs) := by
  induction bs with
  | nil => exact fc _
  | cons _ _ ih => exact (cell_closed.app (fc _)).app ih

theorem cell_eval (hx : Closed x) (hy : Closed y) (n f : Tm) :
    Steps (run (run cell x y) n f) (run f x y) := by
  apply Steps.trans (Steps.left (Steps.left (Steps.left Steps.beta)))
  simp only [inst,sub,up,push_zero,push_succ,ren,run,hx.ren_eq]
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  simp only [inst,sub,up,push_zero,push_succ,hx.sub_eq,hy.ren_eq]
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,hx.sub_eq,hy.sub_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,hx.sub_eq,hy.sub_eq]
  exact .refl

theorem read_tape (bs : List Bool) :
    Steps (run (tape bs) (flag false) (flag true)) (flag (read bs)) := by
  cases bs with
  | nil => exact leaf_eval _ _ (fc _)
  | cons b bs =>
    exact (cell_eval (fc _) (tape_closed _) _ _).trans (leaf_eval _ _ (fc _))

theorem rest_tape (bs : List Bool) :
    Steps (run (tape bs) (tape []) (flag false)) (tape bs.tail) := by
  cases bs with
  | nil => exact leaf_eval _ _ (fc _)
  | cons b bs =>
    exact (cell_eval (fc _) (tape_closed _) _ _).trans
      (Steps.trans (Steps.left Steps.beta) Steps.beta)

/-- A right fold builds a function of the unconsumed suffix. -/
def tip := app cell (flag true)
def fork := lam (lam (lam (run cell (flag false) (app (var 2) (app (var 1) (var 0))))))
def bits (x : Tm) := run x tip fork

theorem tip_closed : Closed tip := cell_closed.app (fc _)
theorem fork_closed : Closed fork := by simp [Closed,Scoped,fork,run,cell,flag]
theorem bits_closed (t : BTree) : Closed (bits (treeCode t)) :=
  ((treeCode_closed t).app tip_closed).app fork_closed

theorem fork_eval (h : Closed l) (g : Closed r) :
    Steps (app (run fork l r) x) (run cell (flag false) (app l (app r x))) := by
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  simp only [inst,sub,up,push_zero,push_succ,ren,run,h.ren_eq,cell_closed.sub_eq,(fc false).sub_eq]
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,h.sub_eq,g.ren_eq,cell_closed.sub_eq,(fc false).sub_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,h.sub_eq,g.sub_eq,cell_closed.sub_eq,(fc false).sub_eq]
  exact .refl

theorem encode_tape (t : BTree) (xs : List Bool) :
    Steps (app (bits (treeCode t)) (tape xs)) (tape (word t ++ xs)) := by
  induction t generalizing xs with
  | leaf => exact (leaf_eval tip fork tip_closed).left
  | node l r ih jh =>
    apply Steps.trans (Steps.left (node_eval_closed _ _ _ _
      (treeCode_closed l) (treeCode_closed r) tip_closed fork_closed))
    apply Steps.trans (fork_eval (bits_closed l) (bits_closed r))
    simp only [word,List.cons_append,List.append_assoc]
    exact ((jh xs).right.trans (ih _)).right

/-- The rule checker also accepts a finite tree as its time witness. -/
def fuel : BTree → Nat
  | .leaf => 0
  | .node _ r => fuel r + 1

theorem fuel_nat (n : Nat) : fuel (natTree n) = n := by
  induction n <;> simp_all [fuel,natTree]

def tick := lam inc
def ticks (w : Tm) := run w (numeral 0) tick
theorem tick_closed : Closed tick := inc_closed.scoped 1

theorem to_fuel (w : BTree) : Steps (ticks (treeCode w)) (numeral (fuel w)) := by
  induction w with
  | leaf => exact leaf_eval _ _ (numeral_closed _)
  | node l r _ ih =>
    apply Steps.trans (node_eval_closed _ _ _ _ (treeCode_closed l) (treeCode_closed r)
      (numeral_closed 0) tick_closed)
    apply Steps.trans (Steps.left Steps.beta)
    rw [inst,inc_closed.sub_eq]
    exact ih.right

end HP.Turing
