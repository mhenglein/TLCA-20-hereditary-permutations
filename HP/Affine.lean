import HP.MarkerTransfer

/-! Finitely many tests for natural affine forms with shared parameters.
For each coordinate try the small values and one large value. Choose
that last value after sampling the remaining coordinates, so unrelated
forms do not accidentally coincide. -/
namespace HP.Marker

structure Form where
  offset : Nat
  coeffs : List Nat
  deriving DecidableEq, Repr

abbrev Args := List Nat

def dot : List Nat → Args → Nat
  | a::as, x::xs => a*x + dot as xs
  | _, _ => 0

def Form.eval (p : Form) (xs : Args) := p.offset + dot p.coeffs xs
def Form.rate (p : Form) := p.coeffs.headD 0
def Form.rest (p : Form) : Form := ⟨p.offset,p.coeffs.tail⟩
def Form.plug (x : Nat) (p : Form) : Form := ⟨p.offset + p.rate*x,p.coeffs.tail⟩

theorem Form.cons (p : Form) (x : Nat) (xs : Args) :
    p.eval (x::xs) = p.rate*x + p.rest.eval xs := by
  obtain ⟨b,_|⟨a,as⟩⟩ := p <;>
    simp [eval,dot,rate,rest,Nat.add_comm,Nat.add_left_comm]

theorem Form.plug_eval (x : Nat) (p : Form) (xs : Args) :
    (plug x p).eval xs = p.eval (x::xs) := by
  rw [cons]
  simp [eval,plug,rest,Nat.add_assoc,Nat.add_left_comm]

/-- For two different slopes there is at most one crossing. Rounding
down may forbid a harmless point as well. -/
def crossing (ys : Args) (p q : Form) :=
  (p.rest.eval ys - q.rest.eval ys) / (q.rate - p.rate)

theorem crossing_eq (a : p.rate < q.rate) (h : p.eval (x::ys) = q.eval (x::ys)) :
    crossing ys p q = x := by
  rw [Form.cons,Form.cons] at h
  have e : p.rest.eval ys - q.rest.eval ys = (q.rate - p.rate) * x := by
    rw [Nat.sub_mul]
    omega
  rw [crossing,e,Nat.mul_div_cancel_left _ (by omega)]

def forbidden (s : Nat) (ps : List Form) (ys : Args) :=
  ps.flatMap fun p => ps.filterMap fun q =>
    if p.rate < q.rate ∧ s ≤ crossing ys p q then some (crossing ys p q - s) else none

/-- One more candidate than the number of forbidden offsets. -/
def gap (ns : List Nat) :=
  ((List.range (ns.length+1)).find? (fun i => !(ns.contains i))).getD 0

theorem gap_ok (ns : List Nat) : gap ns ≤ ns.length ∧ gap ns ∉ ns := by
  unfold gap
  cases e : (List.range (ns.length+1)).find? (fun i => !(ns.contains i)) with
  | none =>
    have inc : List.range (ns.length+1) ⊆ ns := by
      intro j h
      have := List.find?_eq_none.mp e j h
      simpa using this
    have b := Fixed.distinct_bound (Fixed.range_distinct _) inc
    rw [List.length_range] at b
    omega
  | some i =>
    have b := List.mem_range.mp (List.mem_of_find?_eq_some e)
    have m := List.find?_some e
    exact ⟨Nat.le_of_lt_succ b,by simpa using m⟩

def high (s : Nat) (ps : List Form) (ys : Args) := s + gap (forbidden s ps ys)

theorem high_bounds (s : Nat) (ps : List Form) (ys : Args) :
    s ≤ high s ps ys ∧ high s ps ys ≤ s + ps.length * ps.length := by
  have len (qs : List Form) : (qs.flatMap fun p => ps.filterMap fun q =>
      if p.rate < q.rate ∧ s ≤ crossing ys p q then some (crossing ys p q - s)
      else none).length ≤ qs.length * ps.length := by
    induction qs with
    | nil => simp
    | cons p qs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (List.length_filterMap_le _ _)
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.le_trans (gap_ok _).1 (len ps)) _⟩

theorem high_distinct {ps : List Form} (i : p ∈ ps) (j : q ∈ ps) (a : p.rate < q.rate)
    (ys : Args) (s : Nat) :
    p.eval (high s ps ys :: ys) ≠ q.eval (high s ps ys :: ys) := by
  intro h
  have e := crossing_eq a h
  apply (gap_ok (forbidden s ps ys)).2
  apply List.mem_flatMap.mpr
  refine ⟨p,i,List.mem_filterMap.mpr ⟨q,j,?_⟩⟩
  rw [if_pos ⟨a,by rw [e]; exact (high_bounds ..).1⟩,e,high,Nat.add_sub_cancel_left]

theorem high_equal {ps : List Form} (i : p ∈ ps) (j : q ∈ ps)
    (h : p.eval (high s ps ys :: ys) = q.eval (high s ps ys :: ys)) :
    p.rate = q.rate ∧ p.rest.eval ys = q.rest.eval ys := by
  have a : p.rate = q.rate := by
    have l : ¬ p.rate < q.rate := fun u => high_distinct i j u ys s h
    have r : ¬ q.rate < p.rate := fun u => high_distinct j i u ys s h.symm
    omega
  rw [Form.cons,Form.cons,a] at h
  exact ⟨a,Nat.add_left_cancel h⟩

/-- A change of indices may preserve or introduce equalities, never
break an equality. Every changed index is high at both ends. -/
structure Represents (s : Nat) (ps : List Form) (ys xs : Args) : Prop where
  large : ∀ p ∈ ps, p.eval xs = p.eval ys ∨ s ≤ p.eval ys ∧ s ≤ p.eval xs
  same : ∀ p ∈ ps, ∀ q ∈ ps, p.eval ys = q.eval ys → p.eval xs = q.eval xs

theorem Represents.low (h : Represents s (ps.map (Form.plug x)) ys xs) :
    Represents s ps (x::ys) (x::xs) := by
  constructor
  · intro p i
    simpa only [Form.plug_eval] using h.large _ (List.mem_map_of_mem i)
  · intro p i q j
    simpa only [Form.plug_eval] using
      h.same _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j)

theorem Represents.high (h : Represents s (ps.map Form.rest) ys xs) (b : s ≤ x) :
    Represents s ps (Marker.high s ps ys::ys) (x::xs) := by
  constructor
  · intro p i
    rw [Form.cons,Form.cons]
    by_cases z : p.rate = 0
    · simpa only [z,Nat.zero_mul,Nat.zero_add] using h.large _ (List.mem_map_of_mem i)
    have a := Nat.le_mul_of_pos_left x (Nat.pos_of_ne_zero z)
    have c := Nat.le_mul_of_pos_left (Marker.high s ps ys) (Nat.pos_of_ne_zero z)
    exact .inr ⟨Nat.le_trans (Nat.le_trans (high_bounds s ps ys).1 c) (Nat.le_add_right ..),
      Nat.le_trans (Nat.le_trans b a) (Nat.le_add_right ..)⟩
  · intro p i q j e
    obtain ⟨r,t⟩ := high_equal i j e
    rw [Form.cons,Form.cons,r,h.same _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j) t]

def samples (s : Nat) : Nat → List Form → List Args
  | 0, _ => [[]]
  | n+1, ps =>
    ((List.range s).flatMap fun x =>
      (samples s n (ps.map (Form.plug x))).map (List.cons x)) ++
    ((samples s n (ps.map Form.rest)).map fun ys => high s ps ys :: ys)

theorem sample_length (h : ys ∈ samples s n ps) : ys.length = n := by
  induction n generalizing ys ps with
  | zero => cases List.mem_singleton.mp h; rfl
  | succ n ih =>
    rw [samples] at h
    rcases List.mem_append.mp h with m|m
    · obtain ⟨x,_,v⟩ := List.mem_flatMap.mp m
      obtain ⟨zs,w,rfl⟩ := List.mem_map.mp v
      exact congrArg Nat.succ (ih w)
    · obtain ⟨zs,w,rfl⟩ := List.mem_map.mp m
      exact congrArg Nat.succ (ih w)

theorem sample_exists (s : Nat) (ps : List Form) (xs : Args) :
    ∃ ys ∈ samples s xs.length ps, Represents s ps ys xs := by
  induction xs generalizing ps with
  | nil => exact ⟨[],List.mem_cons_self,fun _ _ => .inl rfl,fun _ _ _ _ e => e⟩
  | cons x xs ih =>
    rw [List.length_cons,samples]
    by_cases b : x < s
    · obtain ⟨ys,e,h⟩ := ih (ps.map (Form.plug x))
      exact ⟨x::ys,List.mem_append_left _
        (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr b,List.mem_map_of_mem e⟩),h.low⟩
    · obtain ⟨ys,e,h⟩ := ih (ps.map Form.rest)
      exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem e),h.high (by omega)⟩

theorem flat_length {α β : Type} (zs : List α) (g : α → List β) (e : ∀ z, (g z).length = m) :
    (zs.flatMap g).length = zs.length * m := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem sample_count (s n : Nat) (ps : List Form) : (samples s n ps).length = (s+1)^n := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih =>
    rw [samples,List.length_append,List.length_map,ih,flat_length _ _
      (m := (s+1)^n) (by intro i; rw [List.length_map,ih]),
      List.length_range,Nat.pow_succ,Nat.mul_comm,Nat.mul_succ]

theorem sample_bound (h : ys ∈ samples s n ps) :
    ∀ y ∈ ys, y ≤ s + ps.length * ps.length := by
  induction n generalizing ys ps with
  | zero => cases List.mem_singleton.mp h; simp
  | succ n ih =>
    rw [samples] at h
    rcases List.mem_append.mp h with m|m
    · obtain ⟨x,v,e⟩ := List.mem_flatMap.mp m
      obtain ⟨zs,w,rfl⟩ := List.mem_map.mp e
      intro y u
      rcases List.mem_cons.mp u with rfl|l
      · have := List.mem_range.mp v
        omega
      · simpa only [List.length_map] using ih w y l
    · obtain ⟨zs,w,rfl⟩ := List.mem_map.mp m
      intro y u
      rcases List.mem_cons.mp u with rfl|l
      · exact (high_bounds ..).2
      · simpa only [List.length_map] using ih w y l

/-- Extend the finite map from sample indices to actual indices by
identity. Consistency is exactly the one-way equality test above. -/
theorem Represents.extend (h : Represents s ps ys xs) :
    ∃ f, Above s f ∧ ∀ p ∈ ps, f (p.eval ys) = p.eval xs := by
  induction ps with
  | nil => exact ⟨id,fun _ => .inl rfl,by simp⟩
  | cons p ps ih =>
    have t : Represents s ps ys xs :=
      ⟨fun _ i => h.large _ (List.mem_cons_of_mem _ i),
        fun _ i _ j => h.same _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j)⟩
    obtain ⟨g,b,a⟩ := ih t
    refine ⟨fun j => if j = p.eval ys then p.eval xs else g j,?_,?_⟩
    · intro j
      by_cases e : j = p.eval ys
      · subst j
        simpa using h.large p List.mem_cons_self
      · simpa only [if_neg e] using b j
    · intro q m
      dsimp only
      split
      · exact h.same p List.mem_cons_self q m (by symm; assumption)
      · rcases List.mem_cons.mp m with rfl|i
        · contradiction
        · exact a q i

end HP.Marker
