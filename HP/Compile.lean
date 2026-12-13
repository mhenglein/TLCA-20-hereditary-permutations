import HP.Tape

namespace HP.Turing
open Tm HP.Stream Circuit

def counter (n : Nat) := tape (List.replicate n true)
def config (c : Config) := pack (counter c.pc) (pack (tape c.before) (tape c.after))

theorem cc (n : Nat) : Closed (counter n) := tape_closed _
theorem cfg (c : Config) : Closed (config c) :=
  packed (cc _) (packed (tape_closed _) (tape_closed _))

variable {α : Type} {L R : α → Tm}

theorem choose_bit {f g : α → Tm} {s : α → Bool} (cl : ∀ a, Closed (L a))
    (c : Computes L R (fun a => flag (s a))) (x : Computes L R f) (y : Computes L R g)
    (cf : ∀ a, Closed (f a)) :
    Computes L R (fun a => if s a then f a else g a) := by
  apply ((c.use x cl).use y cl).thenSteps
  intro a
  cases s a with
  | true => exact leaf_eval _ _ (cf a)
  | false => exact Steps.trans (Steps.left Steps.beta) Steps.beta

theorem read_code {w : α → List Bool} (cl : ∀ a, Closed (L a))
    (x : Computes L R (fun a => tape (w a))) :
    Computes L R (fun a => flag (read (w a))) :=
  ((x.use (const (fc false)) cl).use (const (fc true)) cl).thenSteps (fun _ => read_tape _)

theorem rest_code {w : α → List Bool} (cl : ∀ a, Closed (L a))
    (x : Computes L R (fun a => tape (w a))) :
    Computes L R (fun a => tape (w a).tail) :=
  ((x.use (const (tape_closed [])) cl).use (const (fc false)) cl).thenSteps (fun _ => rest_tape _)

theorem push_bit {s : α → Bool} {w : α → List Bool} (cl : ∀ a, Closed (L a))
    (b : Computes L R (fun a => flag (s a))) (x : Computes L R (fun a => tape (w a))) :
    Computes L R (fun a => tape (s a :: w a)) :=
  ((const cell_closed).use b cl).use x cl

theorem table_lookup (cl : ∀ a, Closed (L a)) (T : Table) (n : α → Nat)
    (pc : Computes L R (fun a => counter (n a)))
    (F : Option Instruction → α → Tm)
    (closed : ∀ j a, Closed (F j a)) (each : ∀ j, Computes L R (F j)) :
    Computes L R (fun a => F (T[n a]?) a) := by
  induction T generalizing n with
  | nil => simpa using each none
  | cons s T ih =>
    have test := read_code (w := fun a => List.replicate (n a) true) cl pc
    have d : Computes L R (fun a => counter (n a - 1)) := by
      apply (rest_code (w := fun a => List.replicate (n a) true) cl pc).thenSteps
      intro a
      unfold counter
      cases n a <;> simp [List.replicate_succ,Steps.refl]
    have rest := ih (fun a => n a - 1) d
    apply (choose_bit cl test rest (each (some s)) (fun _ => closed _ _)).thenSteps
    intro a
    cases n a <;> simp [List.replicate_succ,read,Steps.refl]

theorem unary_program {f : α → Tm}
    (h : Computes (fun _ => flag false) R f) :
    ∃ u, Closed u ∧ ∀ a, Steps (app u (R a)) (f a) := by
  obtain ⟨u,c,p⟩ := h
  exact ⟨app u (flag false),c.app (fc _),p⟩

private abbrev FromConfig (f : Config → Tm) := Computes (fun _ => flag false) config f
private theorem base (a : Config) : Closed ((fun _ : Config => flag false) a) := fc _
private theorem state_code : FromConfig (fun c => counter c.pc) :=
  (right (R := config)).first base (fun _ => cc _)
    (fun _ => packed (tape_closed _) (tape_closed _))
private theorem tape_pair : FromConfig (fun c => pack (tape c.before) (tape c.after)) :=
  (right (R := config)).second base (fun _ => cc _)
    (fun _ => packed (tape_closed _) (tape_closed _))
private theorem before_code : FromConfig (fun c => tape c.before) :=
  tape_pair.first base (fun _ => tape_closed _) (fun _ => tape_closed _)
private theorem after_code : FromConfig (fun c => tape c.after) :=
  tape_pair.second base (fun _ => tape_closed _) (fun _ => tape_closed _)

private theorem move_code (a : Action) : FromConfig (fun c => config (move c a)) := by
  have w : FromConfig (fun _ => flag a.write) := const (fc _)
  have nx : FromConfig (fun _ => counter a.next) := const (cc _)
  have tail := rest_code base after_code
  unfold move
  cases a.moveRight
  · exact nx.mk ((rest_code base before_code).mk
      (push_bit base (read_code base before_code) (push_bit base w tail)) base) base
  · exact nx.mk ((push_bit base w before_code).mk tail base) base

theorem step_program (T : Table) :
    ∃ u, Closed u ∧ ∀ c, Steps (app u (config c)) (config (step T c)) := by
  let F : Option Instruction → Config → Tm
    | none, c => config c
    | some row, c => config (move c (if read c.after then row.2 else row.1))
  have all : ∀ i, FromConfig (F i) := by
    rintro (_|row)
    · exact right
    · apply (choose_bit base (read_code base after_code) (move_code row.2) (move_code row.1)
        (fun _ => cfg _)).thenSteps
      intro c
      simp only [F]
      cases read c.after <;> exact .refl
  have h := table_lookup base T Config.pc state_code F (by rintro (_|i) c <;> exact cfg _) all
  apply unary_program
  apply h.thenSteps
  intro c
  unfold step
  cases T[c.pc]? <;> exact .refl

theorem halt_program (T : Table) :
    ∃ u, Closed u ∧ ∀ c, Steps (app u (config c)) (flag (halted T c)) :=
  unary_program (table_lookup base T Config.pc state_code
    (fun i _ => flag i.isNone) (fun _ _ => fc _) (fun _ => const (fc _)))

theorem iter_succ (h : Closed f) (n : Nat) (x : Tm) :
    Steps (run (numeral (n+1)) f x) (app f (run (numeral n) f x)) := by
  apply Steps.trans (Steps.left (Steps.left Steps.beta))
  simp only [inst,sub,ren,up,push_zero,push_succ,(numeral_closed n).ren_eq]
  apply Steps.trans (Steps.left Steps.beta)
  simp only [inst,sub,up,push_zero,push_succ,(numeral_closed n).sub_eq,h.ren_eq]
  apply Steps.trans Steps.beta
  simp only [inst,sub,push_zero,(numeral_closed n).sub_eq,h.sub_eq]
  exact .refl

theorem simulate (T : Table) (h : Closed f)
    (p : ∀ c, Steps (app f (config c)) (config (step T c))) (t : BTree) (n : Nat) :
    Steps (run (numeral n) f (config (start t))) (config (execute T t n)) := by
  induction n with
  | zero => exact Steps.trans (Steps.left Steps.beta) Steps.beta
  | succ n ih => exact (iter_succ h n _).trans (ih.right.trans (p _))

theorem bounded (T : Table) : ∃ u, Closed u ∧ ∀ t n,
    Steps (run u (treeCode t) (numeral n)) (flag (halted T (execute T t n))) := by
  obtain ⟨s,hs,ps⟩ := step_program T
  obtain ⟨f,hf,pf⟩ := halt_program T
  let L := fun a : BTree × Nat => treeCode a.1
  let R := fun a : BTree × Nat => numeral a.2
  have cl : ∀ a, Closed (L a) := fun _ => treeCode_closed _
  have input : Computes L R (fun a => tape (word a.1)) := by
    apply ((((left cl).use (const tip_closed) cl).use (const fork_closed) cl).use
      (const (tape_closed [])) cl).thenSteps
    intro a
    simpa [bits,run,L] using encode_tape a.1 []
  have initial : Computes L R (fun a => config (start a.1)) :=
    (const (cc 0)).mk ((const (tape_closed [])).mk input cl) cl
  have output : Computes L R (fun a => config (execute T a.1 a.2)) :=
    ((right.use (const hs) cl).use initial cl).thenSteps (fun a => simulate T hs ps _ _)
  have done := (const hf).use output cl
  obtain ⟨u,c,r⟩ := done
  exact ⟨u,c,fun t n => (r (t,n)).trans (pf _)⟩

end HP.Turing
