import HP.Rebase

/-! Guides record the arities restored by a compression, with children
    indexed both in argument order and in binder order. -/
namespace HP.Deep
open Decision

inductive Guide where
  | cut (extra : Nat)
  | keep (args slots : Nat → Guide)

def Guide.extra : Guide → Nat
  | .cut e => e
  | .keep _ _ => 0

def Guide.side : Guide → Bool → Nat → Guide
  | .cut _, _ => fun _ => .cut 0
  | .keep a s, b => if b then s else a

def tail (f : Nat → Guide) : Nat → Guide := fun i => f (i+1)

def grow (n : Nat) (p : Guide) (a : Nat) := if n ≤ a then a + p.extra else a

inductive Follow (R : Guide → Ty → Ty → Prop) :
    (Nat → Guide) → List Ty → List Ty → Prop where
  | nil : Follow R f [] []
  | cons : R (f 0) A B → Follow R (tail f) xs ys → Follow R f (A::xs) (B::ys)

theorem Follow.mono (h : Follow R f xs ys) (u : ∀ g X Y, R g X Y → S g X Y) :
    Follow S f xs ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (u _ _ _ r) ih

theorem Follow.fixed (h : Follow R f xs ys)
    (u : ∀ g X Y, R g X Y → span X < n - 1 → Y = X)
    (b : span (arrows xs Z) < n) : ys = xs := by
  induction h with
  | nil => rfl
  | cons r _ ih =>
    rw [arrows_cons, span] at b
    rw [u _ _ _ r (by omega), ih (by omega)]

theorem Follow.tags (h : Follow R f xs ys)
    (u : ∀ g X Y, R g X Y → Y.tags = X.tags) :
    (arrows ys Z).tags = (arrows xs Z).tags := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [arrows_cons, arrows_cons, Ty.tags, Ty.tags, u _ _ _ r, ih]

/-- False is the declaration end. A row takes its new length there.
    True is its matching demand, which must use that same length. -/
def Tune (n : Nat) : Nat → Bool → Guide → Ty → Ty → Prop
  | 0, _, _, X, X' => X = .top ∧ X' = .top
  | 1, b, g, X, X' => ∃ k a a', X = row k a ∧ X' = row k a' ∧
      (a < n → a' = a) ∧ (b = false → a' = grow (n+1) g a)
  | d+2, b, g, X, X' => (b = false → ∃ Y, Rel (d+2) X Y) ∧
      ∃ k ds ds', X = arrows ds (.q k) ∧ X' = arrows ds' (.q k) ∧
        Follow (Tune (n-1) (d+1) (!b)) (g.side b) ds ds'

theorem Tune.fixed (h : Tune n d b g X Y) (s : span X < n) : Y = X := by
  induction d generalizing n b g X Y with
  | zero => obtain ⟨rfl,rfl⟩ := h; rfl
  | succ d ih =>
    cases d with
    | zero =>
      obtain ⟨k,a,c,rfl,rfl,e,_⟩ := h
      rw [row_span] at s
      rw [e s]
    | succ d =>
      obtain ⟨_,k,ds,ds',rfl,rfl,q⟩ := h
      rw [q.fixed (fun _ _ _ u => ih u) s]

theorem Tune.tags (h : Tune n d b g X Y) : Y.tags = X.tags := by
  induction d generalizing n b g X Y with
  | zero => obtain ⟨rfl,rfl⟩ := h; rfl
  | succ d ih =>
    cases d with
    | zero =>
      obtain ⟨k,a,c,rfl,rfl,_,_⟩ := h
      rw [row_tags, row_tags]
    | succ d =>
      obtain ⟨_,k,ds,ds',rfl,rfl,q⟩ := h
      exact q.tags (fun _ _ _ u => ih u)

end HP.Deep
