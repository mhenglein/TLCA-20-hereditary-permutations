import HP.Tune

/-! Change both ends of a link at once. Decorate the permutation before
    choosing the new pairs, then lift it again to recover argument order. -/
namespace HP.Deep
open Decision

private def stamp (f : Nat → Guide) : List Link → List (Link × Guide)
  | [] => []
  | x::xs => (x, f 0) :: stamp (tail f) xs

private theorem erase_stamp (f : Nat → Guide) (xs : List Link) :
    (stamp f xs).map Prod.fst = xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [stamp, ih]

private abbrev Entry := (Link × Guide) × Link

private def Good (n d : Nat) (z : Entry) : Prop :=
  Rel d z.2.1 z.2.2 ∧ Tune n d true z.1.2 z.1.1.2 z.2.2 ∧ tagsOf z.2 = tagsOf z.1.1

private theorem choosePairs (m : Nat) (f : Nat → Guide) (ws : List (Link × Guide))
    (ih : ∀ z ∈ ws, ∀ g, ∃ A B, Rel d A B ∧ Tune m d false g z.1.1 A ∧
      Tune n d true z.2 z.1.2 B) :
    ∃ es : List Entry, es.map Prod.fst = ws ∧ (∀ z ∈ es, Good n d z) ∧
      Follow (Tune m d false) f ((ws.map Prod.fst).map Prod.fst)
        ((es.map Prod.snd).map Prod.fst) := by
  induction ws generalizing f with
  | nil => exact ⟨[],rfl,by simp,.nil⟩
  | cons w ws rec =>
    obtain ⟨A,B,r,a,b⟩ := ih w (by simp) (f 0)
    obtain ⟨es,e,u,l⟩ := rec (tail f) (fun z h => ih z (by simp [h]))
    refine ⟨(w,A,B)::es,by simp [e],?_,.cons a l⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨r,b,by simp only [tagsOf,a.tags,b.tags]⟩
    · exact u z h

private theorem readPairs (es : List Entry) (e : es.map Prod.fst = stamp f ys)
    (u : ∀ z ∈ es, Good n d z) :
    Follow (Tune n d true) f (ys.map Prod.snd) ((es.map Prod.snd).map Prod.snd) := by
  induction ys generalizing f es with
  | nil => cases es with
    | nil => exact .nil
    | cons => cases e
  | cons y ys ih =>
    cases es with
    | nil => cases e
    | cons z es =>
      obtain ⟨h,l⟩ := List.cons.inj e
      have a := (u z (by simp)).2.1
      rw [h] at a
      exact .cons a (ih es l (fun w hw => u w (by simp [hw])))

private theorem separate_tags (h : Separate k xs)
    (e : ys.map tagsOf = xs.map tagsOf) : Separate k ys := by
  have v : ∀ zs : List Link, Separate k zs ↔
      (∀ ts ∈ zs.map tagsOf, k ∉ ts) ∧
      (zs.map tagsOf).Pairwise (fun x y => ∀ j ∈ x, j ∉ y) := by
    intro zs
    rw [Separate, List.pairwise_map]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro r ts m
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact r z hz
    · exact fun r z hz => r _ (List.mem_map_of_mem hz)
  rw [v,e,← v]
  exact h

theorem retune (r : Rel d X Y) (m n : Nat) (lo : n ≤ m+1) (hi : m ≤ n+1) (p q : Guide) :
    ∃ X' Y', Rel d X' Y' ∧ Tune m d false p X X' ∧ Tune n d true q Y Y' := by
  induction r generalizing m n p q with
  | zero => exact ⟨_,_,.zero,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | @next xs ys d k h s perm ih =>
    have old := Rel.next h s perm
    cases d with
    | zero =>
      obtain ⟨j,a,l,r⟩ := link_row old
      rw [l,r]
      have sm : a < m+1 → grow (m+1) p a = a := fun b => if_neg (Nat.not_le.mpr b)
      exact ⟨_,_,row_link j (grow (m+1) p a),⟨j,a,_,rfl,rfl,(fun b => sm (by omega)),fun _ => rfl⟩,
        ⟨j,a,_,rfl,rfl,(fun b => sm (by omega)),by simp⟩⟩
    | succ d =>
      obtain ⟨ws,o,e⟩ := reorder perm (erase_stamp (p.side false) ys)
      obtain ⟨es,fe,u,a⟩ := choosePairs (n := (m-1)) (d := d+1) (n-1) (q.side true) ws
        (fun z hz g => ih z.1 (by rw [← e]; exact List.mem_map_of_mem hz) (n-1) (m-1) (by omega) (by omega) g z.2)
      obtain ⟨bs,bp,fb⟩ := reorder o.symm fe
      rw [e] at a
      have b := readPairs bs fb (fun z hz => u z (bp.mem_iff.mpr hz))
      have eq : (es.map Prod.snd).map tagsOf = xs.map tagsOf := by
        rw [← e, ← fe, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left (fun z hz => (u z hz).2.2)
      have new := Rel.next (d := d+1) (xs := es.map Prod.snd)
        (by
          intro x hx
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
          exact (u z hz).1)
        (separate_tags s eq) (bp.symm.map Prod.snd)
      exact ⟨_,_,new,⟨fun _ => ⟨_,old⟩,k,_,_,rfl,rfl,b⟩,
        ⟨by simp,k,_,_,rfl,rfl,a⟩⟩

end HP.Deep
