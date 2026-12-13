import HP.Stream

namespace HP
open Tm HP.Stream

/-- A boolean calculation with a specified truth condition. -/
def Answers (t : Tm) (P : Prop) := ∃ b, Steps t (flag b) ∧ (b = true ↔ P)

theorem Answers.back (s : Steps t u) (a : Answers u P) : Answers t P := by
  obtain ⟨b,r,e⟩ := a
  exact ⟨b,s.trans r,e⟩

theorem Answers.congr (a : Answers t P) (e : P ↔ Q) : Answers t Q := by
  obtain ⟨b,r,u⟩ := a
  exact ⟨b,r,u.trans e⟩

/-- Finite proof trees may have arbitrary labels encoded by subtrees.
    At a leaf the verifier returns its seed. At a fork it combines two states.
    The observation at the root can depend on the subject term. -/
structure Machine (α : Type) where
  seed : α
  join : α → α → α
  accepts : Tm → α → Prop

namespace Machine
variable {α : Type} (M : Machine α)

inductive Derives : α → Prop where
  | tip : Derives M.seed
  | fork : Derives a → Derives b → Derives (M.join a b)

def layer : Nat → α → Prop
  | 0 => fun x => x = M.seed
  | n+1 => fun x => x = M.seed ∨
      ∃ a b, layer n a ∧ layer n b ∧ x = M.join a b

theorem grow (h : M.layer n x) : M.layer (n+1) x := by
  induction n generalizing x with
  | zero => exact .inl h
  | succ n ih =>
    rcases h with h|⟨a,b,l,r,e⟩
    · exact .inl h
    · exact .inr ⟨a,b,ih l,ih r,e⟩

theorem lift_layer (h : M.layer n x) (le : n ≤ m) : M.layer m x := by
  induction le with
  | refl => exact h
  | step _ ih => exact M.grow ih

theorem finite_iff : M.Derives x ↔ ∃ n, M.layer n x := by
  constructor
  · intro h
    induction h with
    | tip => exact ⟨0,rfl⟩
    | @fork a b _ _ ih jh =>
      obtain ⟨n,l⟩ := ih
      obtain ⟨m,r⟩ := jh
      exact ⟨max n m + 1,.inr ⟨a,b,M.lift_layer l (by omega),M.lift_layer r (by omega),rfl⟩⟩
  · rintro ⟨n,u⟩
    induction n generalizing x with
    | zero => change x = _ at u; subst x; exact .tip
    | succ n ih =>
      rcases u with rfl|⟨a,b,l,r,rfl⟩
      · exact .tip
      · exact .fork (ih l) (ih r)

def Recognizes (t : Tm) := ∃ x, M.Derives x ∧ M.accepts t x

/-- Realizers for local operations only. No program for search is assumed. -/
structure Effective (input : Tm → Tm) where
  repr : α → Tm
  combine : Tm
  check : Tm
  reprClosed : ∀ s, Closed (repr s)
  combineClosed : Closed combine
  checkClosed : Closed check
  combineSpec : ∀ a b, Steps (run combine (repr a) (repr b)) (repr (M.join a b))
  checkSpec : ∀ t a, Closed t → Answers (run check (input t) (repr a)) (M.accepts t a)

end Machine

namespace Search

def either (x y : Tm) := run x (flag true) y

theorem either_ans (a : Answers t P) (b : Answers u Q) :
    Answers (either t u) (P ∨ Q) := by
  obtain ⟨m,h,e⟩ := a
  obtain ⟨n,g,f⟩ := b
  have step : Steps (either t u) (either (flag m) (flag n)) := h.left.app g
  apply Answers.back step
  rw [← e,← f]
  cases m <;> cases n
  · exact ⟨false,Steps.trans (Steps.left Steps.beta) Steps.beta,by simp⟩
  · exact ⟨true,Steps.trans (Steps.left Steps.beta) Steps.beta,by simp⟩
  · exact ⟨true,Steps.trans (Steps.left Steps.beta) Steps.beta,by simp⟩
  · exact ⟨true,Steps.trans (Steps.left Steps.beta) Steps.beta,by simp⟩

/-- A finite set is represented by its existential quantifier. -/
def Represents {α : Type} (e : α → Tm) (x : Tm) (S : α → Prop) :=
  Closed x ∧ ∀ (p : Tm) (P : α → Prop), Closed p →
    (∀ a, S a → Answers (app p (e a)) (P a)) →
    Answers (app x p) (∃ a, S a ∧ P a)

def start (z : Tm) := lam (app (var 0) z)
def inner (c p a : Tm) := lam (app p (run c a (var 0)))
def outer (c x p : Tm) := lam (app x (inner c p (var 1)))
def nextLayer (z c : Tm) :=
  lam (lam (either (app (var 0) z) (app (var 1) (outer c (var 2) (var 2)))))
def layers (z c : Tm) (k : Nat) := run (numeral k) (nextLayer z c) (start z)
def search (z c f : Tm) :=
  lam (lam (app (run (var 0) (nextLayer z c) (start z)) (app f (var 1))))

theorem start_closed (h : Closed z) : Closed (start z) := by
  simp [Closed,start,Scoped,h.scoped]

theorem next_closed (h : Closed z) (g : Closed c) : Closed (nextLayer z c) := by
  simp [Closed,nextLayer,either,run,outer,inner,flag,Scoped,h.scoped,g.scoped]

theorem layers_closed (h : Closed z) (g : Closed c) (k : Nat) : Closed (layers z c k) :=
  ((numeral_closed k).app (next_closed h g)).app (start_closed h)

theorem search_closed (h : Closed z) (g : Closed c) (u : Closed f) : Closed (search z c f) := by
  simp [Closed,search,run,Scoped,(next_closed h g).scoped,(start_closed h).scoped,u.scoped]

theorem iterate (h : Closed z) (g : Closed c) (k : Nat) :
    Steps (layers z c (k+1)) (app (nextLayer z c) (layers z c k)) := by
  have a := next_closed h g
  unfold layers run
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  simp only [inst,sub,ren,up,push_zero,push_succ,(numeral_closed k).ren_eq]
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,(numeral_closed k).sub_eq,a.ren_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,(numeral_closed k).sub_eq,a.sub_eq]
  exact .refl

theorem next_eval (h : Closed z) (g : Closed c) (l : Closed x) (u : Closed p) :
    Steps (run (nextLayer z c) x p)
      (either (app p z) (app x (outer c x p))) := by
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,ren,up,push_zero,push_succ,either,outer,inner,run,flag,
    l.ren_eq,h.sub_eq,g.sub_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,ren,up,push_zero,push_succ,l.sub_eq,h.sub_eq,g.sub_eq,u.ren_eq]
  exact .refl

theorem search_eval (h : Closed z) (g : Closed c) (u : Closed f) (b : Closed t) (k : Nat) :
    Steps (run (search z c f) t (numeral k)) (app (layers z c k) (app f t)) := by
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,run,(next_closed h g).sub_eq,(start_closed h).sub_eq,
    u.sub_eq,b.ren_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,(next_closed h g).sub_eq,(start_closed h).sub_eq,u.sub_eq,b.sub_eq]
  exact .refl

variable {α : Type} {M : Machine α} {input : Tm → Tm} (E : M.Effective input)

theorem outer_eval (h : Closed c) (g : Closed x) (u : Closed p) (b : Closed a) :
    Steps (app (outer c x p) a) (app x (inner c p a)) := by
  apply Steps.trans Steps.beta
  simp only [inst,inner,run,sub,up,push_zero,push_succ,h.sub_eq,g.sub_eq,u.sub_eq,b.ren_eq]
  exact .refl

theorem inner_eval (h : Closed c) (u : Closed p) (b : Closed a) :
    Steps (app (inner c p a) y) (app p (run c a y)) := by
  apply Steps.trans Steps.beta
  simp only [inst,run,sub,push_zero,h.sub_eq,u.sub_eq,b.sub_eq]
  exact .refl

theorem layer_repr (k : Nat) :
    Represents E.repr (layers (E.repr M.seed) E.combine k) (M.layer k) := by
  have z := E.reprClosed M.seed
  have c := E.combineClosed
  induction k with
  | zero =>
    refine ⟨layers_closed z c 0,?_⟩
    intro p P hp A
    have w : Steps (layers (E.repr M.seed) E.combine 0) (start (E.repr M.seed)) :=
      Steps.trans (Steps.left Steps.beta) Steps.beta
    apply Answers.back w.left
    apply Answers.back Steps.beta
    simp only [inst,sub,push_zero,z.sub_eq]
    exact (A M.seed rfl).congr (by simp [Machine.layer])
  | succ k ih =>
    let x := layers (E.repr M.seed) E.combine k
    have l : Closed x := ih.1
    refine ⟨layers_closed z c _,?_⟩
    intro p P hp A
    apply Answers.back (iterate z c k).left
    apply Answers.back (next_eval z c l hp)
    have o : Closed (outer E.combine x p) := by
      simp [Closed,outer,inner,run,Scoped,c.scoped,l.scoped,hp.scoped]
    have pairs : Answers (app x (outer E.combine x p))
        (∃ a, M.layer k a ∧ ∃ b, M.layer k b ∧ P (M.join a b)) := by
      apply ih.2 _ _ o
      intro a ha
      apply Answers.back (outer_eval c l hp (E.reprClosed a))
      apply ih.2
      · simp [Closed,inner,run,Scoped,c.scoped,hp.scoped,(E.reprClosed a).scoped]
      intro b hb
      apply Answers.back (inner_eval c hp (E.reprClosed a))
      apply Answers.back (E.combineSpec a b).right
      exact A _ (.inr ⟨a,b,ha,hb,rfl⟩)
    apply (either_ans (A M.seed (.inl rfl)) pairs).congr
    constructor
    · rintro (hs|⟨a,ha,b,hb,h⟩)
      · exact ⟨_,.inl rfl,hs⟩
      · exact ⟨_,.inr ⟨a,b,ha,hb,rfl⟩,h⟩
    · rintro ⟨s,hs,r⟩
      rcases hs with rfl|⟨a,b,ha,hb,rfl⟩
      · exact .inl r
      · exact .inr ⟨a,ha,b,hb,r⟩

def program := search (E.repr M.seed) E.combine E.check

theorem program_closed : Closed (program E) :=
  search_closed (E.reprClosed _) E.combineClosed E.checkClosed

theorem program_spec (t : Tm) (ht : Closed t) (hi : Closed (input t)) (k : Nat) :
    Answers (run (program E) (input t) (numeral k))
      (∃ a, M.layer k a ∧ M.accepts t a) := by
  apply Answers.back (search_eval (E.reprClosed _) E.combineClosed E.checkClosed hi k)
  exact (layer_repr E k).2 _ _ (E.checkClosed.app hi) (fun a _ => E.checkSpec t a ht)

end Search
end HP
