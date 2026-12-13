import HP.Retune
import HP.RowTest

/-! A declaration or demand is either fixed below the bound or comes
    from a marker witness. Only one side at a time can use the latter. -/
namespace HP.Deep
open Tm Decision

def Small (n : Nat) (X Y : Ty) := span X < n ∧ Y = X

def Adapt (n : Nat) (flex sign : Bool) (g : Guide) (X Y : Ty) :=
  Small n X Y ∨ (flex = true ∧ ∃ d, Tune n d sign g X Y)

theorem Adapt.fixed (h : Adapt n l s p X Y) (b : span X < n) : Y = X := by
  rcases h with h|⟨_,d,h⟩
  · exact h.2
  · exact h.fixed b

theorem Adapt.rigid (h : Adapt n false s p X Y) : Small n X Y :=
  h.elim id fun e => by cases e.1

/-- Also covers suffixes left by application or abstraction. -/
def Track (n : Nat) (flex sign : Bool) (f : Nat → Guide) (X Y : Ty) :=
  Small n X Y ∨ (flex = true ∧ ∃ k ds ds', X = arrows ds (.q k) ∧
    Y = arrows ds' (.q k) ∧ Follow (Adapt (n-1) true (!sign)) f ds ds')

theorem Track.fixed (h : Track n l s f X Y) (b : span X < n) : Y = X := by
  rcases h with h|⟨_,k,ds,ds',rfl,rfl,q⟩
  · exact h.2
  · rw [q.fixed (fun _ _ _ a => a.fixed) b]

theorem Track.rigid (h : Track n false s f X Y) : Small n X Y :=
  h.elim id fun e => by cases e.1

theorem Track.arr (h : Track n l s f (.arr A B) Y) :
    ∃ C D, Y = .arr C D ∧ Adapt (n-1) l (!s) (f 0) A C ∧ Track n l s (tail f) B D := by
  rcases h with ⟨b,rfl⟩|⟨rfl,k,ds,ds',e,rfl,q⟩
  · rw [span] at b
    exact ⟨_,_,rfl,.inl ⟨by omega,rfl⟩,.inl ⟨by omega,rfl⟩⟩
  · cases q with
    | nil => cases e
    | cons a t =>
      cases e
      exact ⟨_,_,rfl,a,.inr ⟨rfl,k,_,_,rfl,rfl,t⟩⟩

theorem Track.meet (h : Track n l s f (.meet A B) Y) :
    Y = .meet A B ∧ Track n l s f A A ∧ Track n l s f B B := by
  rcases h with ⟨b,rfl⟩|⟨_,k,ds,ds',e,_⟩
  · rw [span] at b
    exact ⟨rfl,.inl ⟨by omega,rfl⟩,.inl ⟨by omega,rfl⟩⟩
  · cases ds <;> cases e

theorem Track.marker (h : Track n l s f (.p j) Y) : Y = .p j := by
  rcases h with ⟨_,e⟩|⟨_,k,ds,ds',e,_⟩
  · exact e
  · cases ds <;> cases e

theorem Track.top (h : Track n l s f .top Y) : Y = .top := by
  rcases h with ⟨_,e⟩|⟨_,k,ds,ds',e,_⟩
  · exact e
  · cases ds <;> cases e

theorem span_part (e : B ∈ parts A) : span B ≤ span A := by
  induction A with
  | top => cases e
  | meet X Y ih jh =>
    rw [span]
    rcases List.mem_append.mp e with e|e
    · exact Nat.le_trans (ih e) (Nat.le_max_left ..)
    · exact Nat.le_trans (jh e) (Nat.le_max_right ..)
  | _ => cases List.mem_singleton.mp e; exact Nat.le_refl _

theorem Track.part (u : Track n l s f X Y) (e : A ∈ parts X) :
    ∃ B ∈ parts Y, Track n l s f A B := by
  have copy := u
  rcases copy with ⟨b,rfl⟩|⟨flag,k,ds,ds',rfl,rfl,_⟩
  · exact ⟨A,e,.inl ⟨Nat.lt_of_le_of_lt (span_part e) b,rfl⟩⟩
  ·
    rw [chain_parts] at e
    cases List.mem_singleton.mp e
    exact ⟨_,by rw [chain_parts]; exact List.mem_cons_self,u⟩

theorem Tune.deep (h : Tune n (d+2) b g X Y) :
    Track n true b (g.side b) X Y := by
  obtain ⟨_,k,ds,ds',rfl,rfl,q⟩ := h
  exact .inr ⟨rfl,k,_,_,rfl,rfl,q.mono (fun _ _ _ a => .inr ⟨rfl,_,a⟩)⟩

theorem row_track (n : Nat) (f : Nat → Guide) (k a : Nat) :
    Track n true false f (row k a) (row k a) := by
  refine .inr ⟨rfl,k,_,_,row_chain k a,row_chain k a,?_⟩
  induction a generalizing f with
  | zero => exact .nil
  | succ a ih =>
    rw [List.replicate_succ]
    exact .cons (.inr ⟨rfl,0,rfl,rfl⟩) (ih _)

/-- A *demand* row that is actually used has length below the cutoff.
    Its declaration partner therefore left it unchanged. -/
theorem demand (b : 0 < n) (v : Γ[i]? = some X) (x : Adapt n l false p X X')
    (y : Adapt n (!l) true g Y Y') (a : m ≤ ts.length)
    (h : Has Γ (branch i m ts) Y) : Track n (!l) true (g.side true) Y Y' := by
  rcases y with y|⟨e,d,t⟩
  · exact .inl y
  rw [e]
  cases d with
  | zero => obtain ⟨rfl,rfl⟩ := t; exact .inl ⟨b,rfl⟩
  | succ d =>
    cases d with
    | zero =>
      obtain ⟨k,r,r',rfl,rfl,c,_⟩ := t
      have z := (old_row (m := m) (ts := ts) v h).2
      have l0 : l = false := by simpa using e
      subst l
      have := x.rigid.1
      have r0 : r < n := by omega
      exact .inl ⟨by rw [row_span]; exact r0,by rw [c r0]⟩
    | succ d => exact t.deep

/-- The guide at the head advances once for each argument. -/
inductive Spine (n : Nat) (l : Bool) (Γ Δ : List Ty) :
    (Nat → Guide) → Tm → Tm → Prop where
  | var : Γ[i]? = some X → Δ[i]? = some X' → Track n l false f X X' →
      Spine n l Γ Δ f (var i) (var i)
  | app : Spine n l Γ Δ f a b →
      (∀ D D', Adapt (n-1) l true (f 0) D D' → Has Γ u D → Has Δ t D') →
      Spine n l Γ Δ (tail f) (app a u) (app b t)

theorem Spine.part (s : Spine n l Γ Δ f u t) (h : Has Γ u Y) (e : A ∈ parts Y) :
    ∃ B, Has Δ t B ∧ Track n l false f A B := by
  induction s generalizing A Y with
  | var v w a =>
    rcases origins h e with ⟨_,T,z,v',c⟩|⟨_,_,_,_,z,_⟩|⟨_,z⟩ <;> cases z
    cases Option.some.inj (v.symm.trans v')
    obtain ⟨B,b,r⟩ := a.part c
    exact ⟨B,part_typed (.var w) b,r⟩
  | app _ g ih =>
    rcases origins h e with ⟨_,_,z,_⟩|⟨_,_,X,Y,z,m,p,c⟩|⟨_,z⟩ <;> cases z
    obtain ⟨B,b,r⟩ := ih m List.mem_cons_self
    obtain ⟨C,D,rfl,a,d⟩ := r.arr
    obtain ⟨E,q,w⟩ := d.part c
    exact ⟨E,part_typed (.app b (g _ _ a p)) q,w⟩

theorem Spine.finish (s : Spine n l Γ Δ f u t)
    (y : Track n (!l) true g Y Y') (h : Has Γ u Y) : Has Δ t Y' := by
  have copy := y
  rcases copy with ⟨b,rfl⟩|⟨flag,k,ds,ds',rfl,rfl,_⟩
  ·
    apply from_parts
    intro A e
    obtain ⟨B,v,r⟩ := s.part h e
    rw [r.fixed (Nat.lt_of_le_of_lt (span_part e) b)] at v
    exact v
  ·
    have l0 : l = false := by simpa using flag
    subst l
    obtain ⟨B,v,r⟩ := s.part (A := arrows ds (.q k)) h
      (by cases ds <;> exact List.mem_cons_self)
    rw [y.fixed r.rigid.1,← r.rigid.2]
    exact v

end HP.Deep
