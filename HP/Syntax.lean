import Init

namespace HP

inductive Tm where
  | var (i : Nat)
  | app (m n : Tm)
  | lam (b : Tm)
  deriving Repr, DecidableEq

open Tm

def push {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | i+1 => f i

@[simp] theorem push_zero {α : Type} (a : α) (f : Nat → α) : push a f 0 = a := rfl
@[simp] theorem push_succ {α : Type} (a : α) (f : Nat → α) (i : Nat) : push a f (i+1) = f i := rfl

def liftR (r : Nat → Nat) := push 0 (fun i => r i + 1)
def ren (r : Nat → Nat) : Tm → Tm
  | var i => var (r i)
  | app m n => app (ren r m) (ren r n)
  | lam b => lam (ren (liftR r) b)

def up (s : Nat → Tm) := push (var 0) (fun i => ren Nat.succ (s i))
def sub (s : Nat → Tm) : Tm → Tm
  | var i => s i
  | app m n => app (sub s m) (sub s n)
  | lam b => lam (sub (up s) b)

def inst (b a : Tm) := sub (push a var) b
def apps (t : Tm) (args : List Tm) := args.foldl app t
def lams : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => lam (lams n t)

def Scoped (k : Nat) : Tm → Prop
  | var i => i < k
  | app m n => Scoped k m ∧ Scoped k n
  | lam b => Scoped (k+1) b
def Closed := Scoped 0

inductive Weak : Tm → Tm → Prop where
  | beta : Weak (app (lam b) a) (inst b a)
  | left : Weak m n → Weak (app m a) (app n a)

inductive WH : Tm → Tm → Prop where
  | refl : WH t t
  | step : Weak t u → WH u v → WH t v

theorem WH.trans (h : WH t u) (g : WH u v) : WH t v := by
  induction h with
  | refl => exact g
  | step w _ ih => exact .step w (ih g)

theorem WH.left (h : WH t u) : WH (app t a) (app u a) := by
  induction h with
  | refl => exact .refl
  | step w _ ih => exact .step (.left w) ih

theorem WH.beta : WH (app (lam b) a) (inst b a) := .step .beta .refl

inductive Head : Tm → Nat → Nat → List Tm → Prop where
  | neu : WH t (apps (var i) ts) → Head t 0 i ts
  | lam : WH t (lam b) → Head b l i ts → Head t (l+1) i ts

inductive PairwiseRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : PairwiseRel R [] []
  | cons : R a b → PairwiseRel R as bs → PairwiseRel R (a::as) (b::bs)

def PS : Nat → Nat → Tm → Prop
  | 0, _, _ => True
  | d+1, i, t => ∃ l ts, Head t l (i+l) ts ∧
      ∃ xs, List.Perm xs (List.range l) ∧ PairwiseRel (PS d) xs ts

def Test (d : Nat) (t : Tm) : Prop := ∃ b, WH t (lam b) ∧ PS d 0 b
def Permutator (t : Tm) : Prop := ∀ d, Test (d+1) t

end HP
