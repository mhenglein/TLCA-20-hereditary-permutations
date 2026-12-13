import HP.Walk
import HP.Clash
import HP.RowTest

/-! Width compression with one-way preservation. A wide node becomes a
    cap with variable children. Its guide remembers how much to restore. -/
namespace HP.Deep
open Tm Decision Fixed

/-- Restoring arity on a declaration side preserves every possible
    marker test. Deep old links exclude such tests altogether. -/
theorem restore_markers (t : Tune n (d+1) false p X X')
    (c : PairwiseRel (TreeAt w h) js us) (all : ∀ j, j < us.length → j ∈ js)
    (size : p.extra = 0 ∨ us.length = n+1) (len : ts.length = us.length + p.extra) :
    Markers X X' us ts p.extra := by
  intro Γ Δ i m j b v v' a
  cases d with
  | zero =>
    obtain ⟨k,r,r',rfl,rfl,_,g⟩ := t
    obtain ⟨l,e⟩ := (row_marker v).mp a
    rw [show m+1+p.extra = m+p.extra+1 by omega]
    apply (row_marker v').mpr
    have y : r' = r + p.extra := by
      rw [g rfl,grow]
      rcases size with h|h
      · simp [h]
      · rw [if_pos (h ▸ l : n+1 ≤ r)]
    rw [len,y]
    exact ⟨Nat.add_le_add_right l _,e.imp_right (fun h => congrArg (· + p.extra) h)⟩
  | succ d =>
    obtain ⟨Y,r⟩ := t.1 rfl
    exact (clash v r c (all m b) a).elim

theorem split_head (b : 0 < n) (x : Adapt n l false p X X')
    (y : Adapt n (!l) true p Y Y') :
    (Small n X X' ∧ Adapt n true true p Y Y') ∨
    ((∃ d, Tune n (d+1) false p X X') ∧ Small n Y Y') := by
  cases l with
  | false => exact .inl ⟨x.rigid,y⟩
  | true =>
    have q := Adapt.rigid (show Adapt n false true p Y Y' from y)
    rcases x with x|⟨_,d,t⟩
    · exact .inl ⟨x,.inl q⟩
    cases d with
    | zero =>
      obtain ⟨rfl,rfl⟩ := t
      exact .inl ⟨⟨b,rfl⟩,.inl q⟩
    | succ d => exact .inr ⟨⟨_,t⟩,q⟩

theorem keep_head (x : Tune n (d+1) false (.keep a f) X X') :
    Track n true false a X X' := by
  cases d with
  | zero =>
    obtain ⟨k,r,r',rfl,rfl,_,u⟩ := x
    rw [u rfl,show grow (n+1) (.keep a f) r = r by simp [grow,Guide.extra]]
    exact row_track n a k r
  | succ => exact x.deep

theorem retain (p : js.Perm (List.range m))
    (a : PairwiseRel (TreeAt (n+1) n) js us) (t : js.length = ts.length)
    (c : Children n s js us ts) :
    Moves (n+1) i (.keep (args s js) (order m s)) (branch i m us) (branch i m ts) := by
  have b : 0 < n+1 := by omega
  have len := p.length_eq.trans (List.length_range (n := m))
  have u : us.length = m := a.length_eq.symm.trans len
  have lo : ∀ j ∈ js, m ≤ j → False :=
    fun j hj b => Nat.not_lt.mpr b (List.mem_range.mp (p.mem_iff.mp hj))
  intro l Γ Δ X X' Y Y' v w x y h
  rcases split_head b x y with ⟨x',y'⟩|⟨⟨d',r⟩,y'⟩
  · have z := demand (l := false) (p := .cut 0) (m := m) (ts := us) (X' := X')
      b v (.inl x') y' (by omega) h
    exact walk (l := false) c (.inl x') (by simp) (by omega) v w
      (fun j hj b => (lo j hj b).elim) z h
  · have q := restore_markers (ts := ts) r a
      (fun j b => p.mem_iff.mpr (List.mem_range.mpr (by omega))) (.inl rfl)
      (by simp only [Guide.extra]; omega)
    exact walk c (keep_head r) (fun _ => q) (by omega) v w
      (fun j hj b => (lo j hj b).elim) (.inl y') h

theorem restore (b : 0 < n) (e : n+1 ≤ m) (a : ts.length = m) :
    Moves n i (.cut (m-(n+1))) (cap i (n+1)) (branch i m ts) := by
  intro l Γ Δ X X' Y Y' v w x y h
  have u : ((List.range (n+1)).map var).length = n+1 := by simp
  rcases split_head b x y with ⟨x',y'⟩|⟨⟨d,r⟩,b',rfl⟩
  · exact wide_small b v x' y' u (by omega) e h
  · have q := restore_markers (ts := ts) r (variables 0 0 (List.range (n+1)))
      (fun j h => List.mem_range.mpr (by omega)) (.inr u)
      (by simp only [Guide.extra]; omega)
    have z := wide_large (m := n+1) q (by omega) v w (by omega) h
    simpa only [Guide.extra,Nat.add_sub_of_le e] using z

theorem compress (g : PS n i t) : Compress n i t := by
  induction n generalizing i t with
  | zero =>
    refine ⟨var i,.cut 0,rfl,?_⟩
    intro l Γ Δ X X' Y Y' v w x y h
    cases l with
    | false => exact (Nat.not_lt_zero _ x.rigid.1).elim
    | true => exact (Nat.not_lt_zero _ (Adapt.rigid
        (show Adapt 0 false true _ Y Y' from y)).1).elim
  | succ n ih =>
    obtain ⟨m,ts,w,js,p,c⟩ := g
    suffices Compress (n+1) i (branch i m ts) by
      obtain ⟨u,q,g,r⟩ := this
      exact ⟨u,q,g,fun l Γ Δ X X' Y Y' x y a b h =>
        w.steps.typed.mpr (r l Γ Δ X X' Y Y' x y a b h)⟩
    by_cases e : n+1+1 ≤ m
    · have a : ts.length = m := c.length_eq.symm.trans (p.length_eq.trans List.length_range)
      exact ⟨cap i (n+1+1),_,.inl rfl,restore (by omega) e a⟩
    · obtain ⟨us,s,g,h⟩ := chooseChildren (c.mono (fun _ _ u => ih u))
        (p.nodup_iff.mpr (distinct_range _))
      exact ⟨_,_,.inr ⟨m,js,us,by omega,p,g,rfl⟩,
        retain p (g.mono fun _ _ a => a.bound) c.length_eq h⟩

end HP.Deep
