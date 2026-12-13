import HP.Head
import HP.Lists
import HP.Types

namespace HP

open Tm Ty

@[simp] theorem arrows_nil : arrows [] b = b := rfl
@[simp] theorem arrows_cons : arrows (a::as) b = arr a (arrows as b) := rfl
theorem arrows_append : arrows (xs ++ ys) b = arrows xs (arrows ys b) :=
  List.foldr_append

theorem arrows_inj {as bs : List Ty} (e : arrows as (q j) = arrows bs (q k)) :
    as = bs ∧ j = k := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => cases e
    | cons b bs =>
      obtain ⟨rfl,h⟩ := Ty.arr.inj e
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

/-- At a spine, intersection projections can select any component. -/
def Components (P : Ty → Prop) : Ty → Prop
  | .top => True
  | .meet a b => Components P a ∧ Components P b
  | a => P a

def Simple (A : Ty) := A = .top ∨ ∃ ds k, A = arrows ds (.q k)
def SimpleCtx (Γ : List Ty) := ∀ A ∈ Γ, Simple A

theorem simple_components (s : Simple A) (h : P A) : Components P A := by
  rcases s with rfl | ⟨_|⟨a,ds⟩, k, rfl⟩
  · trivial
  · exact h
  · exact h

theorem Simple.tail (s : Simple (arrows xs A)) : Simple A := by
  induction xs with
  | nil => exact s
  | cons a xs ih =>
    apply ih
    rcases s with e | ⟨_|⟨b,bs⟩,k,e⟩
    · cases e
    · cases e
    · exact .inr ⟨bs,k,(Ty.arr.inj e).2⟩

theorem PairwiseRel.snoc {α β : Type} {R : α → β → Prop}
    {as : List α} {bs : List β} {a : α} {b : β} (h : PairwiseRel R as bs) (g : R a b) : PairwiseRel R (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons g .nil
  | cons r _ ih => exact .cons r ih

def Origin (Γ : List Ty) (i : Nat) (ts : List Tm) (A : Ty) :=
  ∃ ds, Γ[i]? = some (arrows ds A) ∧ PairwiseRel (Has Γ) ts ds

theorem spine_components (g : SimpleCtx Γ) (h : Has Γ (apps (.var i) ts) A) :
    Components (Origin Γ i ts) A := by
  generalize he : apps (.var i) ts = t at h
  induction h generalizing ts with
  | var h =>
    induction ts using snocInd with
    | nil =>
      change Tm.var _ = Tm.var _ at he
      cases he
      exact simple_components (g _ (List.mem_of_getElem? h)) ⟨[],h,.nil⟩
    | snoc => rw [apps_single] at he; cases he
  | @app Γ m B A n hm hn ih _ =>
    induction ts using snocInd with
    | nil => cases he
    | snoc ts a _ =>
      rw [apps_single] at he
      obtain ⟨rfl,rfl⟩ := Tm.app.inj he
      obtain ⟨ds,hv,rs⟩ : Origin Γ i ts (.arr B A) := ih g rfl
      have v : Γ[i]? = some (arrows (ds ++ [B]) A) := by rw [arrows_append]; exact hv
      exact simple_components (Simple.tail (g _ (List.mem_of_getElem? v))) ⟨_,v,rs.snoc hn⟩
  | intro _ _ ih jh => exact ⟨ih g he,jh g he⟩
  | fst _ ih => exact (ih g he).1
  | snd _ ih => exact (ih g he).2
  | top => trivial
  | lam | perm => exact ((neu_stop _ _).2 _ he).elim

theorem spine_q (g : SimpleCtx Γ) (h : Has Γ (apps (.var i) ts) (arrows bs (.q k))) :
    ∃ ds, Γ[i]? = some (arrows (ds ++ bs) (.q k)) ∧ PairwiseRel (Has Γ) ts ds := by
  have a := spine_components g h
  have b : Origin Γ i ts (arrows bs (.q k)) := by cases bs <;> exact a
  simpa only [Origin, arrows_append] using b

theorem no_spine_p (h : Has [] (apps (.var i) ts) (.p d)) : False := by
  obtain ⟨ds,v,_⟩ : Origin [] i ts (.p d) :=
    spine_components (by simp [SimpleCtx]) h
  simp at v

theorem use_args (h : Has Γ t (arrows ds A)) (rs : PairwiseRel (Has Γ) ts ds) :
    Has Γ (apps t ts) A := by
  induction rs generalizing t with
  | nil => exact h
  | cons a _ ih => exact ih (.app h a)

end HP
