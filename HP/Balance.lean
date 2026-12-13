import HP.Shape

/-! Two-sided bounds for judgments at a proper subtree. When only one side
    excludes positive markers, the other can use arbitrary relation types.
    The roles exchange as we pass from a parent to a child. -/
namespace HP.Joint
open Ty Tm Decision

/-- The arrow chains in marker witnesses always end in a tag.
    A bare universal type is also allowed at depth zero. -/
inductive Plain : Ty → Prop where
  | top : Plain .top
  | tag : Plain (.q k)
  | arrow : Plain X → Plain Y → Y ≠ .top → Plain (.arr X Y)

theorem plain_chain (g : ∀ X ∈ xs, Plain X) : Plain (arrows xs (.q k)) := by
  induction xs with
  | nil => exact .tag
  | cons x xs ih =>
    exact .arrow (g _ List.mem_cons_self) (ih fun _ e => g _ (List.mem_cons_of_mem _ e))
      (by cases xs <;> intro h <;> cases h)

theorem plain_link (r : Rel d X Y) : Plain X ∧ Plain Y := by
  induction r with
  | zero => exact ⟨.top,.top⟩
  | next _ _ p ih =>
    constructor
    · apply plain_chain
      intro T e
      obtain ⟨x,v,rfl⟩ := List.mem_map.mp e
      exact (ih _ (p.mem_iff.mp v)).2
    · apply plain_chain
      intro T e
      obtain ⟨x,v,rfl⟩ := List.mem_map.mp e
      exact (ih _ v).1

theorem Plain.end_tag (g : Plain X) (z : X ≠ .top) :
    ∃ ds k, X = arrows ds (.q k) := by
  induction g with
  | top => exact (z rfl).elim
  | tag => exact ⟨[],_,rfl⟩
  | @arrow X Y _ _ e _ ih =>
    obtain ⟨ds,k,p⟩ := ih e
    exact ⟨X::ds,k,by rw [arrows_cons,p]⟩

/-- Result tags are allowed only at positive positions. -/
def clearTags (b : Bool) : Ty → Bool
  | .q _ => b
  | .meet X Y => clearTags b X && clearTags b Y
  | .arr X Y => clearTags (!b) X && clearTags b Y
  | _ => true

inductive Mode where
  | fixed
  | flexible
  | clean
  | first
  deriving DecidableEq, Repr

def Mode.flip : Mode → Mode
  | .fixed => .flexible
  | .flexible => .fixed
  | .first => .first
  | .clean => .clean

@[simp] theorem Mode.twice (s : Mode) : s.flip.flip = s := by cases s <;> rfl

/-- Only the flexible side can use a type beyond the current span budget. -/
def Limits (s : Mode) (b : Bool) (n : Nat) (A : Ty) : Prop :=
  match s with
  | .fixed => span A < n ∧ Safe b A
  | .flexible => span A < n ∨ Plain A
  | .clean => span A < n ∧ clearTags b A = true
  | .first => span A < n ∧ Allows b A

theorem Limits.up (g : Limits s b n A) : Limits s b (n+1) A := by
  cases s with
  | flexible => exact Or.imp_left (fun x => Nat.lt_succ_of_lt x) g
  | _ => exact ⟨Nat.lt_succ_of_lt g.1,g.2⟩

theorem Limits.arrow (g : Limits s b (n+1) (.arr X Y)) :
    Limits s (!b) n X ∧ Limits s b n Y := by
  have aux (a : span (.arr X Y) < n+1) : span X < n ∧ span Y < n := by
    have g' : max (span X) (span Y) < n := Nat.lt_of_succ_lt_succ a
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left ..) g',Nat.lt_of_le_of_lt (Nat.le_max_right ..) g'⟩
  cases s with
  | flexible =>
    rcases g with g|g
    · exact ⟨.inl (aux g).1,.inl (aux g).2⟩
    · cases g with | arrow x y => exact ⟨.inr x,.inr y⟩
  | fixed => exact ⟨⟨(aux g.1).1,g.2.1⟩,(aux g.1).2,g.2.2⟩
  | clean =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp g.2
    exact ⟨⟨(aux g.1).1,x⟩,(aux g.1).2,y⟩
  | first =>
    obtain ⟨x,y⟩ := allow_arr.mp g.2
    exact ⟨⟨(aux g.1).1,x⟩,(aux g.1).2,y⟩

theorem Limits.meet (g : Limits s b n (.meet X Y)) : Limits s b n X ∧ Limits s b n Y := by
  have aux (a : span (.meet X Y) < n) : span X < n ∧ span Y < n := by
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left ..) a,Nat.lt_of_le_of_lt (Nat.le_max_right ..) a⟩
  cases s with
  | flexible =>
    rcases g with g|g
    · exact ⟨.inl (aux g).1,.inl (aux g).2⟩
    · cases g
  | fixed => exact ⟨⟨(aux g.1).1,g.2.1⟩,(aux g.1).2,g.2.2⟩
  | clean =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp g.2
    exact ⟨⟨(aux g.1).1,x⟩,(aux g.1).2,y⟩
  | first =>
    obtain ⟨x,y⟩ := allow_meet.mp g.2
    exact ⟨⟨(aux g.1).1,x⟩,(aux g.1).2,y⟩

theorem Limits.part (g : Limits s b n A) (e : B ∈ parts A) : Limits s b n B := by
  induction A with
  | top => cases e
  | meet X Y ih jh =>
    rcases List.mem_append.mp e with e|e
    · exact ih g.meet.1 e
    · exact jh g.meet.2 e
  | _ => cases List.mem_singleton.mp e; exact g

def Slot (s : Mode) (Γ : List Ty) (i n : Nat) :=
  ∃ X, Γ[i]? = some X ∧ Limits s false n X

def Agree (s : Mode) (Γ : List Ty) (n : Nat) (t u : Tm) :=
  ∀ A, Limits s.flip true n A → (Has Γ t A ↔ Has Γ u A)

theorem Slot.shift (e : Slot s Γ i n) (X : Ty) : Slot s (X::Γ) (i+1) n := by
  obtain ⟨Y,v,g⟩ := e
  exact ⟨Y,by simpa using v,g⟩

theorem Agree.symm (g : Agree s Γ n t u) : Agree s Γ n u t :=
  fun A a => (g A a).symm

inductive Aligned (s : Mode) (Γ : List Ty) (n : Nat) : Tm → Tm → Prop where
  | var : Slot s Γ i (n+1) → Aligned s Γ n (var i) (var i)
  | app : Aligned s Γ n f g → Agree s.flip Γ n t u → Aligned s Γ n (app f t) (app g u)

theorem Aligned.symm (a : Aligned s Γ n t u) : Aligned s Γ n u t := by
  induction a with
  | var e => exact .var e
  | app _ g ih => exact .app ih g.symm

/-- Track a single listed component. The assembled intersection need
    not be a plain type, even when each component is plain. -/
theorem transfer (a : Aligned s Γ n t u) (h : Has Γ t A) (e : B ∈ parts A) :
    Limits s false (n+1) B ∧ Has Γ u B := by
  induction a generalizing A B with
  | var f =>
    rcases origins h e with ⟨_,T,z,v,c⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    obtain ⟨X,w,b⟩ := f
    cases Option.some.inj (w.symm.trans v)
    exact ⟨b.part c,part_typed (.var v) c⟩
  | app _ g ih =>
    rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,X,Y,z,m,p,c⟩|⟨_,z⟩ <;> cases z
    obtain ⟨b,v⟩ := ih m List.mem_cons_self
    have q : Limits s.flip.flip true n X := by rw [Mode.twice]; exact b.arrow.1
    exact ⟨b.arrow.2.up.part c,part_typed (.app v ((g X q).mp p)) c⟩

theorem carry (a : Aligned s Γ n t u) (h : Has Γ t A) : Has Γ u A :=
  from_parts fun _ e => (transfer a h e).2

end HP.Joint
