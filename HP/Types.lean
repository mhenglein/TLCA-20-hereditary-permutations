import HP.Syntax

namespace HP

/-- 'p d' denotes the positive index p_(d+1). -/
inductive Ty where
  | top
  | q (k : Nat)
  | p (d : Nat)
  | arr (a b : Ty)
  | meet (a b : Ty)
  deriving DecidableEq, Repr

def arrows (xs : List Ty) (b : Ty) := xs.foldr Ty.arr b

def Ty.tags : Ty → List Nat
  | .q k => [k]
  | .p _ | .top => []
  | .arr a b | .meet a b => a.tags ++ b.tags

abbrev Link := Ty × Ty
def tagsOf (p : Link) := p.1.tags ++ p.2.tags

def Separate (k : Nat) (xs : List Link) : Prop :=
  (∀ x ∈ xs, k ∉ tagsOf x) ∧
  xs.Pairwise (fun x y => ∀ j ∈ tagsOf x, j ∉ tagsOf y)

/-- Pairs in xs are in binder order. The left arrow consumes arguments in ys order. -/
inductive Rel : Nat → Ty → Ty → Prop where
  | zero : Rel 0 .top .top
  | next {xs ys : List Link} {d k : Nat} :
      (∀ x ∈ xs, Rel d x.1 x.2) → Separate k xs → ys.Perm xs →
      Rel (d+1) (arrows (ys.map Prod.snd) (.q k)) (arrows (xs.map Prod.fst) (.q k))

inductive Has : List Ty → Tm → Ty → Prop where
  | var : Γ[i]? = some A → Has Γ (.var i) A
  | lam : Has (A::Γ) b B → Has Γ (.lam b) (.arr A B)
  | app : Has Γ m (.arr A B) → Has Γ n A → Has Γ (.app m n) B
  | intro : Has Γ m A → Has Γ m B → Has Γ m (.meet A B)
  | fst : Has Γ m (.meet A B) → Has Γ m A
  | snd : Has Γ m (.meet A B) → Has Γ m B
  | top : Has Γ m .top
  | perm : Rel (d+1) A B → Has (A::Γ) b B → Has Γ (.lam b) (.p d)

inductive Beta : Tm → Tm → Prop where
  | beta : Beta (.app (.lam b) a) (inst b a)
  | left : Beta m n → Beta (.app m a) (.app n a)
  | right : Beta m n → Beta (.app a m) (.app a n)
  | lam : Beta b c → Beta (.lam b) (.lam c)

end HP
