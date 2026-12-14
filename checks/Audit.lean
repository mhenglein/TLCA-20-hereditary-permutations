import HP
import Lean

open HP

-- Lock the externally reported quantifiers as well as checking proof dependencies.
example (m : Tm) (d : Nat) : Has [] m (.p d) ↔ Test (d+1) m := depth_iff
example (m : Tm) (d : Nat) : Has [] m (.p d) ↔ FullTest (d+1) m := full_depth_iff
example (m : Tm) : FullTree m ↔ Hereditary m := full_tree_iff
example (m : Tm) : TLCA m ↔ Closed m ∧ ∀ d, Has [] m (.p d) := tlca_iff
example (m : Tm) : Hereditary m ↔ ∀ n, Has [] m (Ty.p (2^n-1)) := powers_iff
example (S : Nat → Prop) :
    (∀ t, Closed t → ((∀ d, S d → Has [] t (.p d)) ↔ Hereditary t)) ↔
      ∀ n, ∃ d, S d ∧ n ≤ d := subfamily_iff S
example : ¬ Turing.Recognizable Hereditary := Turing.not_recognizable
example : ¬ Turing.Recognizable TLCA := Turing.not_recognizable_closed
example (T : Turing.Table) :
    ¬ (∀ t, Closed t → ((∃ n, Turing.halted T (Turing.execute T (enc t) n) = true) ↔ Hereditary t)) :=
  Turing.no_recognizer T
example (S : Turing.Presentation) :
    ¬ (∀ t, Closed t → (S.Typable t ↔ Hereditary t)) := S.obstruction
example : ¬ RE Hereditary := not_re
example : ¬ RE TLCA := tlca_not_re
example (R : Rules) (E : R.Effective) :
    ¬ (∀ t, Closed t → (R.Typable t ↔ Hereditary t)) := R.obstruction E
example : (∀ d, Has [] infiniteTerm (.p d)) ∧ ¬ FiniteHP infiniteTerm := infinite_all

-- This quantifies over arbitrary types. Only intersection paths expose a marker.
example (A : Ty) (n : Nat) (h : ∀ t, Closed t → FiniteHP t → Has [] t A) :
    Has [] (Family.bad n) A ↔ ∀ d path, Proj path A (.p d) → d+1 ≤ n :=
  Family.common_exact h
example (S : Ty → Prop) :
    (∀ t, Closed t → ((∀ A, S A → Has [] t A) ↔ Hereditary t)) ↔
    (∀ t, Closed t → Hereditary t → ∀ A, S A → Has [] t A) ∧
    (∀ n, ∃ d, (∃ A path, S A ∧ Proj path A (.p d)) ∧ n ≤ d) :=
  Family.family_iff S

#print axioms HP.Head.unique
#print axioms HP.tree_iff
#print axioms HP.hereditary_iff
#print axioms HP.anti_substitution
#print axioms HP.beta_iff
#print axioms HP.has_head_q
#print axioms HP.read_link
#print axioms HP.Scheme.realize
#print axioms HP.soundness
#print axioms HP.completeness
#print axioms HP.depth_iff
#print axioms HP.full_depth_iff
#print axioms HP.strategy_iff
#print axioms HP.characterization
#print axioms HP.full_tree_iff
#print axioms HP.tlca_iff
#print axioms HP.on_closed
#print axioms HP.swap_all
#print axioms HP.swap_at_two
#print axioms HP.duplicate_tests
#print axioms HP.bottom_tests
#print axioms HP.erased_divergence
#print axioms HP.infinite_all
#print axioms HP.free_erasure
#print axioms HP.p_exact
#print axioms HP.p_mono
#print axioms HP.subfamily_iff
#print axioms HP.sparse_iff
#print axioms HP.powers_iff
#print axioms HP.code_inj
#print axioms HP.code_closed
#print axioms HP.diag_spec
#print axioms HP.diagonal_closed
#print axioms HP.diagonal_spec
#print axioms HP.Stream.prefix_iff
#print axioms HP.Stream.complement
#print axioms HP.flags_distinct
#print axioms HP.not_enumerable_on_closed
#print axioms HP.not_re
#print axioms HP.tlca_not_re
#print axioms HP.Search.program_spec
#print axioms HP.Machine.enumerable
#print axioms HP.no_finitary
#print axioms HP.no_single_type
#print axioms HP.Rules.machine_iff
#print axioms HP.Rules.enumerable
#print axioms HP.Rules.obstruction
#print axioms HP.Rules.fixed_type

#print axioms HP.Rules.encodeList_injective
#print axioms HP.Turing.word_prefix
#print axioms HP.Turing.input_injective
#print axioms HP.Turing.encode_tape
#print axioms HP.Turing.to_fuel
#print axioms HP.Turing.step_program
#print axioms HP.Turing.halt_program
#print axioms HP.Turing.simulate
#print axioms HP.Turing.bounded
#print axioms HP.Turing.to_witness
#print axioms HP.Turing.recognizable_re
#print axioms HP.Turing.no_recognizer
#print axioms HP.Turing.not_recognizable
#print axioms HP.Turing.not_recognizable_closed
#print axioms HP.Turing.Presentation.allowed_iff
#print axioms HP.Turing.Presentation.derivation_iff
#print axioms HP.Turing.Presentation.typable_iff
#print axioms HP.Turing.Presentation.effective
#print axioms HP.Turing.Presentation.enumerable
#print axioms HP.Turing.Presentation.obstruction
#print axioms HP.Turing.Presentation.fixed_type

#print axioms HP.Family.link_weight
#print axioms HP.Family.charge
#print axioms HP.Family.transfer
#print axioms HP.Family.endless_no_head
#print axioms HP.Family.width_bound
#print axioms HP.Family.wide_transfer
#print axioms HP.Family.unary_transfer
#print axioms HP.Family.chain_transfer
#print axioms HP.Family.good
#print axioms HP.Family.closed_bad
#print axioms HP.Family.bad_exact
#print axioms HP.Family.bad_fails
#print axioms HP.Family.common_arrow
#print axioms HP.Family.common_exact
#print axioms HP.Family.necessary
#print axioms HP.Family.family_iff

section
open HP HP.Coverage
example (A : Ty) : (∀ t, Closed t → FiniteHP t → Has [] t A) ↔
    (∀ t, Closed t → Hereditary t → Has [] t A) := common_iff
example (S : Ty → Prop) :
    ¬ (∀ t, Closed t → ((∀ A, S A → Has [] t A) ↔ FiniteHP t)) := no_family_for_fhp S
example (t : Tm) : Hereditary t ↔ ∀ n, ∃ u, Closed u ∧ FiniteHP u ∧
    ∀ A, rank A ≤ n → (Has [] u A ↔ Has [] t A) := approximation_iff
example (k m : Nat) : rank (window k) = 2 ∧
    (Has [] (Tm.lam (Family.wide m)) (window k) ↔ m ≤ k) := ⟨window_rank k, wide_iff m k⟩
end

section
open HP HP.ArrowDepth
example (n d : Nat) : Has [] (Tm.lam (Family.chain n diverge)) (Ty.arr (req d) (req d)) ↔ d ≤ n := loop_iff
example (t : Tm) (h : Hereditary t) (d : Nat) : Has [] t (target d) := all_good h d
example (n d : Nat) : Has [] (Family.bad n) (target d) := all_arrows_miss n d
end

#print axioms HP.Coverage.link_rank
#print axioms HP.Coverage.spine
#print axioms HP.Coverage.under_lam
#print axioms HP.Coverage.finite_cut
#print axioms HP.Coverage.finite_representative
#print axioms HP.Coverage.forces
#print axioms HP.Coverage.common_forces
#print axioms HP.Coverage.covers_iff
#print axioms HP.Coverage.common_iff
#print axioms HP.Coverage.exact_iff
#print axioms HP.Coverage.no_family_for_fhp
#print axioms HP.Coverage.approximation_iff
#print axioms HP.Coverage.least_iff
#print axioms HP.Coverage.one_marker
#print axioms HP.Coverage.window_rank
#print axioms HP.Coverage.arity_iff
#print axioms HP.Coverage.wide_iff
#print axioms HP.Coverage.next_width
#print axioms HP.ArrowDepth.sufficient
#print axioms HP.ArrowDepth.enough
#print axioms HP.ArrowDepth.all_good
#print axioms HP.ArrowDepth.plain_var
#print axioms HP.ArrowDepth.plain_app
#print axioms HP.ArrowDepth.child
#print axioms HP.ArrowDepth.no_arrow
#print axioms HP.ArrowDepth.loop_closed
#print axioms HP.ArrowDepth.loop_test
#print axioms HP.ArrowDepth.fails_at
#print axioms HP.ArrowDepth.loop_iff
#print axioms HP.ArrowDepth.all_arrows_miss

-- A counterexample is returned as a term. An unsupported input is separate.
section
open HP.Decision HP.Tm HP.Ty
example (A : Ty) (s : MarkerFree A) :
    (∀ t, Closed t → Hereditary t → Has [] t A) ↔
      ∀ u, Compact (span A) 0 u → Has [] (lam u) A := markerFree_width s
example (A : Ty) (s : supported A = true) :
    solve A = .yes ↔ ∀ t, Closed t → Hereditary t → Has [] t A := solve_complete s
example (A : Ty) (t : Tm) (h : solve A = .no t) :
    Closed t ∧ FiniteHP t ∧ ¬ Has [] t A := solve_no h
example (A : Ty) (h : solve A = .yes) :
    ∀ t, Closed t → Hereditary t → Has [] t A := solve_yes h
example (A : Ty) (s : MarkerFree A) :
    Decidable (∀ t, Closed t → Hereditary t → Has [] t A) := decideMarkerFree A s
example (r : Nat) :
    Closed (Need.term r) ∧ FiniteHP (Need.term r) ∧ Has [] (Need.term r) Need.goal ∧
    ∀ Y Z, Rel 2 Y Z → Has [Y,Need.input] (lam (Need.body r)) Z → r < span Z :=
  Need.unbounded r

-- Exercise the actual programs on successes, failures, and the boundary.
#guard classify (.arr .top .top) == .yes
#guard classify (Coverage.window 1) == .no (lam (cap 0 2))
#guard solve (.meet (.p 10) (.arr (.p 7) .top)) == .yes
#guard supported (.arr (.arr (.p 0) .top) .top)
#guard !(supported (.arr (.arr (.p 1) .top) .top))
#guard (analyse (cap 0 2) [row 0 2]).test (.p 0)
#guard !((analyse (cap 0 2) [row 0 1]).test (.p 0))
#guard solve Need.goal == .no Decision.identity
#guard solve (.arr (.arr (.p 1) .top) .top) == .yes
#guard solve (.arr (.p 1) (.p 1)) == .no (tooWide (.p 1) (.p 1))
#guard solve (let X := Ty.arr (.p 1) (.arr .top .top); .arr X X) == .unsupported
end

#print axioms HP.Decision.safe_iff
#print axioms HP.Decision.MarkerFree.safe
#print axioms HP.Decision.Safe.allows
#print axioms HP.Decision.row_link
#print axioms HP.Decision.link_row
#print axioms HP.Decision.spine_bound
#print axioms HP.Decision.old_row
#print axioms HP.Decision.first_choices
#print axioms HP.Decision.first_bound
#print axioms HP.Decision.neutral
#print axioms HP.Decision.overflow
#print axioms HP.Decision.carry_first
#print axioms HP.Decision.block
#print axioms HP.Decision.compress
#print axioms HP.Decision.bounded
#print axioms HP.Decision.Compact.valid
#print axioms HP.Decision.common_bounded
#print axioms HP.Decision.markerFree_width
#print axioms HP.Decision.orders_iff
#print axioms HP.Decision.product_ok
#print axioms HP.Decision.walk_ok
#print axioms HP.Decision.probe_none
#print axioms HP.Decision.probe_some
#print axioms HP.Decision.find_none
#print axioms HP.Decision.find_some
#print axioms HP.Decision.synth_var
#print axioms HP.Decision.synth_app
#print axioms HP.Decision.intro_exact
#print axioms HP.Decision.compact_check
#print axioms HP.Decision.sample_exact
#print axioms HP.Decision.checker_ok
#print axioms HP.Decision.yes_iff
#print axioms HP.Decision.no_sound
#print axioms HP.Decision.unsupported_iff
#print axioms HP.Decision.markerFree_iff
#print axioms HP.Decision.decideCoverage
#print axioms HP.Decision.decideMarkerFree
#print axioms HP.Decision.family_decision
#print axioms HP.Decision.Need.typed
#print axioms HP.Decision.Need.finite
#print axioms HP.Decision.Need.necessary
#print axioms HP.Decision.Need.unbounded
#print axioms HP.Decision.endless_iff
#print axioms HP.Decision.identity_iff
#print axioms HP.Decision.identity_only
#print axioms HP.Decision.wide_failure
#print axioms HP.Decision.solve_correct
#print axioms HP.Decision.solve_yes
#print axioms HP.Decision.solve_no
#print axioms HP.Decision.solve_complete

section
open Fixed Decision Tm

example (A : Ty) (t : Tm) (n : Normal t) :
    Has [] t A ↔ Small A (width t A) [] t A := intermediate_iff n
example (A : Ty) (t : Tm) (n : Normal t) :
    test t A = true ↔ Has [] t A := test_iff n
example (A : Ty) : (∀ t, Closed t → Hereditary t → Has [] t A) ↔
    ∀ n, search A n = none := coverage_iff
example (A : Ty) : (∃ t, Closed t ∧ Hereditary t ∧ ¬ Has [] t A) ↔
    ∃ n t, search A n = some t := failure_iff
example (A : Ty) (n : Nat) (t : Tm) (h : search A n = some t) :
    Closed t ∧ FiniteHP t ∧ ¬ Has [] t A := (search_some h).1

private def nested := Ty.arr (.p 1) (.arr .top .top)
private def question := Ty.arr nested nested
#guard width (Need.term 0) Need.goal == 10
#guard test (Need.term 0) Need.goal
#guard !(trial 0 2 (Need.term 0) Need.goal)
#guard search question 0 == none
#guard investigate question 1 == .no (lam (unary (unary (var 0))))
#guard test Decision.identity (.meet (.p 2) (.p 0))
#guard !(test (lam (app (var 0) (var 0))) (.p 0))
#guard test (lam (app (var 0) (var 0))) (.arr (.arr .top (.q 4)) (.q 4))
#guard search (.arr .top .top) 1 == none
end

#print axioms HP.Fixed.name_inj
#print axioms HP.Fixed.fixed
#print axioms HP.Fixed.distinct_bound
#print axioms HP.Fixed.Short.depth
#print axioms HP.Fixed.shrink_link
#print axioms HP.Fixed.possible_link
#print axioms HP.Fixed.run_sound
#print axioms HP.Fixed.breadth_link
#print axioms HP.Fixed.intro_plan
#print axioms HP.Fixed.replay
#print axioms HP.Fixed.complete
#print axioms HP.Fixed.links_iff
#print axioms HP.Fixed.valid_links
#print axioms HP.Fixed.trial_sound
#print axioms HP.Fixed.test_sound
#print axioms HP.Fixed.test_iff
#print axioms HP.Fixed.decideFixed
#print axioms HP.Fixed.Short.names
#print axioms HP.Fixed.Within.link
#print axioms HP.Fixed.Small.within
#print axioms HP.Fixed.Small.typed
#print axioms HP.Fixed.run_small
#print axioms HP.Fixed.intermediate_iff
#print axioms HP.Fixed.TreeAt.valid
#print axioms HP.Fixed.TreeAt.normal
#print axioms HP.Fixed.normalize
#print axioms HP.Fixed.finite_normal
#print axioms HP.Fixed.visit_ok
#print axioms HP.Fixed.search_none
#print axioms HP.Fixed.search_some
#print axioms HP.Fixed.wider
#print axioms HP.Fixed.coverage_iff
#print axioms HP.Fixed.eventually
#print axioms HP.Fixed.failure_iff
#print axioms HP.Fixed.investigate_ok

section
open Uniform Decision Tm
example (A : Ty) (s : positive true A = true) :
    (∀ t, Closed t → Hereditary t → Has [] t A) ↔
      ∀ u, Compact (span A) 0 u → Has [] (lam u) A := positive_width s
example (X Y : Ty) : ignoreArgs (parts X) Y = true ↔
    ∀ (m : Nat) (ts : List Tm), ts.length = m → Has [X] (branch 0 m ts) Y := arbitrary_iff
example (n : Nat) (A : Ty) (s : available A = true) :
    resolve n A = .yes ↔ ∀ t, Closed t → Hereditary t → Has [] t A := resolve_iff s
example (A : Ty) :
    (∃ t, Closed t ∧ Hereditary t ∧ ¬ Has [] t A) ↔
    ∃ n u, resolve n A = .no u := resolve_failure

private def g := two (.arr (.p 1) .top)
private def covered := Ty.arr g g
private def joint := Ty.arr (.meet nested (two .top)) nested
private def outside := Ty.arr (.meet g (.q 9)) g
#guard span covered == 3
#guard !supported covered && positive true covered && !ignores covered
#guard solve covered == .unsupported
#guard resolve 0 covered == .yes
#guard resolve 0 question == .no (lam (unary (cap 0 2)))
#guard !supported joint && !positive true joint && ignores joint
#guard solve joint == .unsupported
#guard resolve 0 joint == .yes
#guard !available outside && resolve 0 outside == .unsupported
#guard available (.meet covered joint)
#guard resolve 0 (.meet covered joint) == .yes
#guard resolve 0 (.meet outside question) == .no (lam (unary (cap 0 2)))
end

#print axioms HP.Uniform.forced
#print axioms HP.Uniform.same_inputs
#print axioms HP.Uniform.each
#print axioms HP.Uniform.spine
#print axioms HP.Uniform.tagged_limit
#print axioms HP.Uniform.any_marker_limit
#print axioms HP.Uniform.wide_end
#print axioms HP.Uniform.long_enough
#print axioms HP.Uniform.under
#print axioms HP.Uniform.expand
#print axioms HP.Uniform.compact_normal
#print axioms HP.Uniform.sufficient
#print axioms HP.Uniform.positive_width
#print axioms HP.Uniform.scan_none
#print axioms HP.Uniform.scan_some
#print axioms HP.Uniform.arbitrary_iff
#print axioms HP.Uniform.arbitrary_common
#print axioms HP.Uniform.mixed
#print axioms HP.Uniform.ignores_ok
#print axioms HP.Uniform.resolve_ok
#print axioms HP.Uniform.no_miss
#print axioms HP.Uniform.resolve_no
#print axioms HP.Uniform.resolve_yes
#print axioms HP.Uniform.resolve_iff
#print axioms HP.Uniform.decideAvailable
#print axioms HP.Uniform.resolve_failure
#print axioms HP.Uniform.available_of_supported
#print axioms HP.Uniform.available_of_positive
#print axioms HP.Uniform.decidePositive

section
open HP.Joint HP.Decision
example (d : Nat) : ∀ t, Closed t → Hereditary t → Has [] t (choice d) :=
  Coverage.common_iff.mp (by_shape d)
example (xs : List Request) (f : xs.all fits = true) (u : Tm) (h : Tree 0 u) :
    ∃ t, Compact (budget xs) 0 t ∧
      ∀ a ∈ xs, (Has [a.1] t a.2 ↔ Has [a.1] u a.2) := profile f h
example (xs : List Request) (h : xs.all fits = true) :
    covers xs = true ↔ ∀ t, Tree 0 t → ∃ a ∈ xs, Has [a.1] t a.2 := Joint.covers_iff h
example (xs : List Request) :
    (∀ n, probe xs n = none) ↔ ∀ t, Tree 0 t → ∃ a ∈ xs, Has [a.1] t a.2 := probes_iff
example (D : Ty) (ys : List Ty) :
    (∀ t, Closed t → Hereditary t → Has [] t (encode D ys)) ↔
    ∀ u, Tree 0 u → ∃ Y ∈ ys, Has [D] u Y :=
  Coverage.common_iff.symm.trans (encode_iff.trans goals_iff)
example (q : Oracle) (h : ∀ D ys, q D ys = true ↔ ∀ u, Tree 0 u → ∃ Y ∈ ys, Has [D] u Y)
    (A : Ty) : Joint.reduce q A = true ↔ ∀ t, Closed t → Hereditary t → Has [] t A :=
  unrestricted q fun D ys => (h D ys).trans goals_iff.symm
example (A : Ty) (g : ready fits A = true) :
    Joint.reduce checkGoals A = true ↔ ∀ t, Closed t → Hereditary t → Has [] t A :=
  decide_iff g
example (A : Ty) (n : Nat) (s : Joint.covered A = true) :
    combined n A = some true ↔ ∀ t, Closed t → Hereditary t → Has [] t A := combined_iff s
end

section
open HP.Joint HP.Uniform HP.Decision
private def P := Ty.p 1
private def T := Ty.arr .top .top
private def twoRows := [[P,P],[T,T]]
private def grid := twoRows ++ [[P,T],[T,P]]
private def boxesAt (rs : List (List Ty)) :=
  boxes (fun ys => covers (goals P ys)) rs 2

#guard !covers (goals P [P]) && !covers (goals P [T])
#guard covers (goals P [P,T])
#guard !covers []
#guard !boxesAt twoRows
#guard boxesAt grid
#guard !boxesAt []
#guard assess (choice 1) == some true
#guard combined 0 (choice 1) == some true
#guard assess (.arr (two P) (two P)) == some false
#guard !fits (Need.input, P)
#guard !ready fits (.arr (.meet (two Need.input) (two P)) (two Need.input))
private def D := Ty.meet (.arr P .top) P
private def X := Ty.meet (.meet (two D) (two T)) (.q 9)
#guard !fits (X, two D)
#guard !available (.arr X (two D))
#guard assess (.arr X (two D)) == some true
end

#print axioms HP.Joint.by_shape
#print axioms HP.Joint.worked
#print axioms HP.Joint.plain_link
#print axioms HP.Joint.transfer
#print axioms HP.Joint.no_chain
#print axioms HP.Joint.no_marker
#print axioms HP.Joint.wide
#print axioms HP.Joint.marker
#print axioms HP.Joint.shared
#print axioms HP.Joint.fits_limits
#print axioms HP.Joint.profile
#print axioms HP.Joint.succeeds_iff
#print axioms HP.Joint.miss_iff
#print axioms HP.Joint.miss_some
#print axioms HP.Joint.covers_iff
#print axioms HP.Joint.decideAlternatives
#print axioms HP.Joint.goals_iff
#print axioms HP.Joint.decideGoals
#print axioms HP.Joint.finite_profile
#print axioms HP.Joint.closed_iff
#print axioms HP.Joint.one
#print axioms HP.Joint.probe_none
#print axioms HP.Joint.probe_some
#print axioms HP.Joint.probes_iff
#print axioms HP.Joint.refute
#print axioms HP.Joint.SameAt.typed
#print axioms HP.Joint.relabel
#print axioms HP.Joint.sat_iff
#print axioms HP.Joint.route_length
#print axioms HP.Joint.take_route
#print axioms HP.Joint.find_route
#print axioms HP.Joint.all_routes
#print axioms HP.Joint.split_partition
#print axioms HP.Joint.boxes_local
#print axioms HP.Joint.boxes_iff
#print axioms HP.Joint.assemble
#print axioms HP.Joint.every_iff
#print axioms HP.Joint.neutral_iff
#print axioms HP.Joint.on_columns
#print axioms HP.Joint.decide_table
#print axioms HP.Joint.exact_sat
#print axioms HP.Joint.decideRows
#print axioms HP.Joint.inspect_iff
#print axioms HP.Joint.descend_iff
#print axioms HP.Joint.reduce_iff
#print axioms HP.Joint.unrestricted
#print axioms HP.Joint.known
#print axioms HP.Joint.decide_iff
#print axioms HP.Joint.decideReady
#print axioms HP.Joint.assess_ok
#print axioms HP.Joint.assess_none
#print axioms HP.Joint.combined_ok
#print axioms HP.Joint.combined_total
#print axioms HP.Joint.combined_iff
#print axioms HP.Joint.decideCovered
#print axioms HP.Joint.finds_failure
#print axioms HP.Joint.common_of_covers
#print axioms HP.Joint.covers_of_common
#print axioms HP.Joint.encode_iff

-- The width/depth bound has no sign or marker-index restriction.
section
open HP.Tm HP.Fixed HP.Decision
example (R : List Joint.Request) : Deep.covers R = true ↔
    ∀ u, Tree 0 u → ∃ a ∈ R, Has [a.1] u a.2 := Deep.covers_iff
example (D : Ty) (S : List Ty) : Deep.covers (Joint.goals D S) = true ↔
    ∀ u, Tree 0 u → ∃ Y ∈ S, Has [D] u Y := Deep.one_child
example (A : Ty) : Deep.counterexample A = none ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := Deep.counterexample_iff
example (A : Ty) : Deep.viaChildren A = true ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := Deep.viaChildren_iff
example (A : Ty) (t : Tm) (h : Deep.counterexample A = some t) :
    (Closed t ∧ FiniteHP t ∧ ¬ Has [] t A) ∧ Normal t ∧
    ∃ u, t = lam u ∧ TreeAt (span A) (span A) 0 u := Deep.counterexample_some h
example (A : Ty) : (∀ t, Closed t → Hereditary t → Has [] t A) ↔
    ∀ u, TreeAt (span A) (span A) 0 u → Has [] (lam u) A := Deep.width_iff
example (A : Ty) : Decidable (∀ t, Closed t → Hereditary t → Has [] t A) :=
  Deep.decideCoverage A
example (A : Ty) : Family.Common A ↔
    ∀ t, Has [] t (.p (Deep.depthBound A - 1)) → Has [] t A := Deep.smaller_marker
example (k : Nat) : span (Coverage.window k) = k+1 ∧ Coverage.rank (Coverage.window k) = 2 ∧
    (∀ d u, TreeAt k d 0 u → Has [] (lam u) (Coverage.window k)) ∧
    TreeAt (k+1) 1 0 (cap 0 (k+1)) ∧ ¬ Has [] (lam (cap 0 (k+1))) (Coverage.window k) :=
  Deep.sharp k

open HP.Deep.Trio
#guard !Joint.fits (Deep.Trio.D, .p 1)
#guard Joint.assess (Joint.encode Deep.Trio.D (demands 1)) == none
#guard Deep.viaChildren (Joint.encode Deep.Trio.D (demands 1))
#guard Deep.covers (Joint.goals Deep.Trio.D (demands 1))
#guard !Deep.covers (Joint.goals Deep.Trio.D [W,R])
#guard !Deep.covers (Joint.goals Deep.Trio.D [W,.p 1])
#guard !Deep.covers (Joint.goals Deep.Trio.D [.p 1,R])
#guard !Deep.covers []
#guard Deep.counterexample Need.goal == some (lam (cap 0 3))
#guard Deep.counterexample (Coverage.window 3) == some (lam (cap 0 4))
#guard Deep.counterexample (.meet .top (.p 47)) == none
#guard Deep.counterexample (.q 9) == some (lam (var 0))
end

#print axioms HP.Deep.spend_row
#print axioms HP.Deep.chain_parts
#print axioms HP.Deep.distinct_range
#print axioms HP.Deep.fit_row
#print axioms HP.Deep.row_component
#print axioms HP.Deep.peel_lams
#print axioms HP.Deep.row_marker
#print axioms HP.Deep.clash
#print axioms HP.Deep.Follow.mono
#print axioms HP.Deep.Follow.fixed
#print axioms HP.Deep.Follow.tags
#print axioms HP.Deep.Tune.fixed
#print axioms HP.Deep.Tune.tags
#print axioms HP.Deep.retune
#print axioms HP.Deep.Adapt.fixed
#print axioms HP.Deep.Track.fixed
#print axioms HP.Deep.Track.arr
#print axioms HP.Deep.Track.part
#print axioms HP.Deep.Tune.deep
#print axioms HP.Deep.row_chain
#print axioms HP.Deep.row_track
#print axioms HP.Deep.demand
#print axioms HP.Deep.Spine.part
#print axioms HP.Deep.Spine.finish
#print axioms HP.Deep.Basis.bound
#print axioms HP.Deep.scan_ok
#print axioms HP.Deep.order_tail
#print axioms HP.Deep.Children.change
#print axioms HP.Deep.chooseChildren
#print axioms HP.Deep.Slots.push
#print axioms HP.Deep.Children.apply
#print axioms HP.Deep.walk
#print axioms HP.Deep.wide_small
#print axioms HP.Deep.wide_large
#print axioms HP.Deep.restore_markers
#print axioms HP.Deep.split_head
#print axioms HP.Deep.keep_head
#print axioms HP.Deep.retain
#print axioms HP.Deep.restore
#print axioms HP.Deep.compress
#print axioms HP.Deep.root
#print axioms HP.Deep.together
#print axioms HP.Deep.cap_iff
#print axioms HP.Deep.capAnswers_iff
#print axioms HP.Deep.checkList_iff
#print axioms HP.Deep.miss_iff
#print axioms HP.Deep.miss_some
#print axioms HP.Deep.covers_iff
#print axioms HP.Deep.decideAlternatives
#print axioms HP.Deep.one_child
#print axioms HP.Deep.viaChildren_iff
#print axioms HP.Deep.prefix_repr
#print axioms HP.Deep.representative
#print axioms HP.Deep.capTest_iff
#print axioms HP.Deep.checkRoot_iff
#print axioms HP.Deep.counterexample_iff
#print axioms HP.Deep.counterexample_some
#print axioms HP.Deep.width_iff
#print axioms HP.Deep.decideCoverage
#print axioms HP.Deep.exposed_le
#print axioms HP.Deep.suffices_depth
#print axioms HP.Deep.smaller_marker
#print axioms HP.Deep.window_all
#print axioms HP.Deep.sharp
#print axioms HP.Deep.Trio.outside
#print axioms HP.Deep.Trio.three
#print axioms HP.Deep.Trio.need_R
#print axioms HP.Deep.Trio.need_W
#print axioms HP.Deep.Trio.need_marker
#print axioms HP.Deep.Trio.encoded

section
-- Solver statements are checked directly against the typing judgments.
open HP.Decision HP.Tm HP.Fixed
example (s : Constraint.Store) (b : Nat) : s.possible b = true ↔
    ∃ ρ, Constraint.Fixes b ρ ∧ s.Ok ρ := Constraint.Store.possible_iff
example (t : Tm) (A : Ty) : Constraint.test t A = true → Has [] t A :=
  Constraint.sound
example (t : Tm) (A : Ty) (n : Fixed.Normal t) :
    Has [] t A → Constraint.test t A = true := Constraint.complete n
example (t : Tm) (A : Ty) (n : Fixed.Normal t) :
    Constraint.test t A = Fixed.test t A := Constraint.same n
example (R : List Joint.Request) :
    Constraint.miss R = Deep.miss R := Constraint.miss_same R
example (R : List Joint.Request) :
    Constraint.covers R = true ↔ ∀ u, Tree 0 u → ∃ a ∈ R, Has [a.1] u a.2 :=
  Constraint.covers_iff
example (A : Ty) :
    Constraint.counterexample A = Deep.counterexample A := Constraint.counterexample_same A
example (A : Ty) : Constraint.counterexample A = none ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := Constraint.counterexample_iff
example (A : Ty) : Constraint.viaChildren A = true ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := Constraint.viaChildren_iff
example (A : Ty) (t : Tm) (h : Constraint.counterexample A = some t) :
    Counter A t ∧ Fixed.Normal t ∧
      ∃ u, t = lam u ∧ TreeAt (span A) (span A) 0 u := Constraint.counterexample_some h
example (i j k d : Nat) :
    Constraint.test Constraint.Example.eta (Constraint.Example.target i j k d) = true ↔
      0 < d ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := Constraint.Example.swap_test
#guard Constraint.Store.possible {eqs := [(0,4),(2,4)], neqs := [(1,2)]} 2
#guard !Constraint.Store.possible {eqs := [(0,4),(2,4)], neqs := [(0,2)]} 2
#guard !Constraint.Store.possible {eqs := [(0,4),(1,4)]} 2
#guard Constraint.test Constraint.Example.eta (Constraint.Example.target 1 2 0 15)
#guard !Constraint.test Constraint.Example.eta (Constraint.Example.target 1 2 0 0)
#guard !Constraint.test Constraint.Example.eta (Constraint.Example.target 1 1 0 15)
#guard !Constraint.test Constraint.Example.eta (Constraint.Example.target 1 2 2 15)
#guard !Constraint.test (lam (app (var 0) (var 0))) (.p 15)
#guard Constraint.test (Need.term 3) Need.goal
#guard Constraint.viaChildren (Joint.encode Deep.Trio.D (Deep.Trio.demands 7))
#guard Constraint.covers (Joint.goals Deep.Trio.D (Deep.Trio.demands 1))
#guard !Constraint.covers (Joint.goals Deep.Trio.D [Deep.Trio.W,Deep.Trio.R])
#guard !Constraint.covers []
#guard Constraint.counterexample Need.goal == some (lam (cap 0 3))
#guard Constraint.counterexample (.meet .top (.p 47)) == none
end

#print axioms HP.Constraint.Store.possible_iff
#print axioms HP.Constraint.Agree.down
#print axioms HP.Constraint.Stable.up
#print axioms HP.Constraint.Stable.and
#print axioms HP.Constraint.Stable.change
#print axioms HP.Constraint.Spec.up
#print axioms HP.Constraint.Spec.change
#print axioms HP.Constraint.Checks.change
#print axioms HP.Constraint.Checks.both
#print axioms HP.Constraint.yes
#print axioms HP.Constraint.impossible
#print axioms HP.Constraint.no
#print axioms HP.Constraint.any_spec
#print axioms HP.Constraint.every_check
#print axioms HP.Constraint.add_ok
#print axioms HP.Constraint.eq_ok
#print axioms HP.Constraint.ne_ok
#print axioms HP.Constraint.fresh_spec
#print axioms HP.Constraint.finish_spec
#print axioms HP.Constraint.sat_iff
#print axioms HP.Constraint.fitsBound
#print axioms HP.Constraint.Fits.up
#print axioms HP.Constraint.Ready.up
#print axioms HP.Constraint.FitsAll.up
#print axioms HP.Constraint.fits_chain
#print axioms HP.Constraint.Fits.split
#print axioms HP.Constraint.Fits.part
#print axioms HP.Constraint.val_id
#print axioms HP.Constraint.val_tags
#print axioms HP.Constraint.pair_tags
#print axioms HP.Constraint.val_parts
#print axioms HP.Constraint.val_chain
#print axioms HP.Constraint.agree_val
#print axioms HP.Constraint.agree_ctx
#print axioms HP.Constraint.agree_pair
#print axioms HP.Constraint.agree_list
#print axioms HP.Constraint.unify_ok
#print axioms HP.Constraint.Ready.tags
#print axioms HP.Constraint.avoid_ok
#print axioms HP.Constraint.disjoint_ok
#print axioms HP.Constraint.apart_ok
#print axioms HP.Constraint.Shape.rel
#print axioms HP.Constraint.Shape.symm
#print axioms HP.Constraint.Shape.of_short
#print axioms HP.Constraint.meaning_pair
#print axioms HP.Constraint.meaning_out_sound
#print axioms HP.Constraint.meaning_sound
#print axioms HP.Constraint.meaning_arr_out
#print axioms HP.Constraint.meaning_meet
#print axioms HP.Constraint.meaning_top
#print axioms HP.Constraint.small_meaning
#print axioms HP.Constraint.meaning_complete
#print axioms HP.Constraint.erase_val
#print axioms HP.Constraint.blank_ok
#print axioms HP.Constraint.skeleton_ok
#print axioms HP.Constraint.layouts_ok
#print axioms HP.Constraint.family_cons
#print axioms HP.Constraint.collect_spec
#print axioms HP.Constraint.pair_join
#print axioms HP.Constraint.ready_join
#print axioms HP.Constraint.permute_eq
#print axioms HP.Constraint.arrange_spec
#print axioms HP.Constraint.block_spec
#print axioms HP.Constraint.align_ext
#print axioms HP.Constraint.admits_iff
#print axioms HP.Constraint.select_spec
#print axioms HP.Constraint.generate_spec
#print axioms HP.Constraint.component_tags
#print axioms HP.Constraint.single
#print axioms HP.Constraint.balance_aux
#print axioms HP.Constraint.balance_ok
#print axioms HP.Constraint.allowed_chain
#print axioms HP.Constraint.allowed_of_typed
#print axioms HP.Constraint.trace_ok
#print axioms HP.Constraint.suffix_ok
#print axioms HP.Constraint.hint_ok
#print axioms HP.Constraint.admits_typed
#print axioms HP.Constraint.provide_ok
#print axioms HP.Constraint.in_image
#print axioms HP.Constraint.slot_ok
#print axioms HP.Constraint.apply_ok
#print axioms HP.Constraint.binder
#print axioms HP.Constraint.marker
#print axioms HP.Constraint.intro_ok
#print axioms HP.Constraint.search_ok
#print axioms HP.Constraint.trial_iff
#print axioms HP.Constraint.sound
#print axioms HP.Constraint.complete
#print axioms HP.Constraint.test_iff
#print axioms HP.Constraint.same
#print axioms HP.Constraint.scan_same
#print axioms HP.Constraint.list_same
#print axioms HP.Constraint.miss_same
#print axioms HP.Constraint.miss_some
#print axioms HP.Constraint.covers_iff
#print axioms HP.Constraint.viaChildren_iff
#print axioms HP.Constraint.counterexample_same
#print axioms HP.Constraint.counterexample_iff
#print axioms HP.Constraint.counterexample_some
#print axioms HP.Constraint.Example.eta_iff
#print axioms HP.Constraint.Example.swap_link
#print axioms HP.Constraint.Example.swap_test

section
open HP.Decision HP.Tm HP.Fixed HP.Ty

example (w d : Nat) (X Y : Ty) :
    Matching.linked w d X Y = true ↔ Rel d X Y ∧ Matching.fan Y ≤ w :=
  (Matching.linked_iff w d X Y).trans Matching.shape_iff
example (d : Nat) (X Y : Ty) :
    Matching.related d X Y = true ↔ Rel d X Y := Matching.related_iff
example (w d n : Nat) (X Y : Ty) (a : Constraint.Fits n X) (b : Constraint.Fits n Y) :
    Constraint.Checks n (Matching.connect w d X Y)
      (fun ρ => Constraint.Shape w d (Constraint.val ρ X) (Constraint.val ρ Y)) :=
  Matching.connect_ok a b
example (t : Tm) (n : Normal (lam t)) (s : Closed (lam t)) (d : Nat) :
    Matching.lead (width (lam t) (.p d)) (d+1) t = some 0 ↔ Has [] (lam t) (.p d) :=
  Matching.lead_typing s n
example (d : Nat) : Has [] (lam (branch 0 2 [var 0,var 0])) (.p d) ↔ d = 0 :=
  Matching.repeated_iff
example (w : Nat) (t : Tm) (A : Ty) :
    Matching.trial w t A = Constraint.trial w t A := Matching.trial_same w t A
example (t : Tm) (A : Ty) :
    Matching.test t A = Constraint.test t A := Matching.test_same t A
example (t : Tm) (A : Ty) : Matching.test t A = true → Has [] t A := Matching.sound
example (t : Tm) (A : Ty) (n : Normal t) :
    Has [] t A → Matching.test t A = true := Matching.complete n
example (R : List Joint.Request) :
    Matching.miss R = Constraint.miss R := Matching.miss_same R
example (R : List Joint.Request) :
    Matching.covers R = true ↔ ∀ u, Tree 0 u → ∃ a ∈ R, Has [a.1] u a.2 :=
  Matching.covers_iff
example (A : Ty) :
    Matching.counterexample A = Constraint.counterexample A := Matching.counterexample_same A
example (A : Ty) : Matching.counterexample A = none ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := Matching.counterexample_iff
example (A : Ty) : Matching.viaChildren A = true ↔
    ∀ t, Closed t → Hereditary t → Has [] t A := Matching.viaChildren_iff

-- The second pairing works after a conflicting first continuation.
-- Names 0,1,2 are fixed, while 3 and 4 can coincide with fixed tags.
#guard Matching.connect 2 2 (arrows [q 3,q 4] (q 0)) (arrows [q 1,q 2] (q 0))
  (Constraint.requireEq 3 2 (Constraint.finish 3)) 5 {}
#guard !Matching.connect 2 2 (arrows [q 3,q 4] (q 0)) (arrows [q 1,q 2] (q 0))
  (Constraint.requireEq 3 4 (Constraint.finish 3)) 5 {}
#guard Matching.related 1 (arrows [.top,.top] (q 0)) (arrows [.top,.top] (q 0))
#guard !Matching.related 1 (arrows [.top,.top] (q 0)) (arrows [.top] (q 0))
#guard !Matching.related 2 (arrows [q 1,q 1] (q 0)) (arrows [q 1,q 1] (q 0))
#guard !Matching.related 3 (arrows [arr (q 2) (q 1),q 2] (q 0))
  (arrows [q 2,arr (q 2) (q 1)] (q 0))
#guard Matching.test Constraint.Example.eta (Constraint.Example.target 1 2 0 15)
#guard !Matching.test Constraint.Example.eta (Constraint.Example.target 1 2 2 15)
#guard Matching.test (lam (branch 0 2 [var 0,var 0])) (.p 0)
#guard !Matching.test (lam (branch 0 2 [var 0,var 0])) (.p 1)
#guard Matching.test (lam (branch 0 2 [var 0,var 1])) (.p 28)
#guard !Matching.trial 1 (lam (branch 0 2 [var 0,var 1])) (.p 1)
#guard Matching.trial 2 (lam (branch 0 2 [var 0,var 1])) (.p 1)
#guard Matching.viaChildren (Joint.encode Deep.Trio.D (Deep.Trio.demands 7))
#guard Matching.covers (Joint.goals Deep.Trio.D (Deep.Trio.demands 1))
#guard !Matching.covers []
#guard Matching.counterexample Need.goal == some (lam (cap 0 3))
end

#print axioms HP.Matching.self_link
#print axioms HP.Matching.refine_good
#print axioms HP.Matching.routes_good
#print axioms HP.Matching.refine_tracks
#print axioms HP.Matching.routes_trace
#print axioms HP.Matching.forced_ready
#print axioms HP.Matching.forced_iff
#print axioms HP.Matching.fan_chain
#print axioms HP.Matching.fan_bound
#print axioms HP.Matching.fit_fan
#print axioms HP.Matching.shape_iff
#print axioms HP.Matching.fan_eq
#print axioms HP.Matching.unpack_ok
#print axioms HP.Matching.unpack_branch
#print axioms HP.Matching.indices_iff
#print axioms HP.Matching.lead_iff
#print axioms HP.Matching.eligible_iff
#print axioms HP.Matching.read_prefix
#print axioms HP.Matching.prefix_of_marker
#print axioms HP.Matching.collect_bounded
#print axioms HP.Matching.assemble
#print axioms HP.Matching.wrap
#print axioms HP.Matching.build_prefix
#print axioms HP.Matching.lead_marker_iff
#print axioms HP.Matching.lead_typing
#print axioms HP.Matching.flat_iff
#print axioms HP.Matching.repeated_iff
#print axioms HP.Matching.under_of
#print axioms HP.Matching.Under.change
#print axioms HP.Matching.Under.both
#print axioms HP.Matching.under_all
#print axioms HP.Matching.viable_ok
#print axioms HP.Matching.under_sat
#print axioms HP.Matching.demand_ok
#print axioms HP.Matching.argument_ok
#print axioms HP.Matching.chooseLinks_ok
#print axioms HP.Matching.guard_ok
#print axioms HP.Matching.body_ok
#print axioms HP.Matching.checkIntro_ok
#print axioms HP.Matching.runMatch_ok
#print axioms HP.Matching.attempt_iff
#print axioms HP.Matching.chain_arrows
#print axioms HP.Matching.chain_sound
#print axioms HP.Matching.pick_perm
#print axioms HP.Matching.pick_of_mem
#print axioms HP.Matching.matchAt_of_links
#print axioms HP.Matching.matchAt_links
#print axioms HP.Matching.shape_key
#print axioms HP.Matching.shape_tags
#print axioms HP.Matching.shape_snd_unique
#print axioms HP.Matching.linked_iff
#print axioms HP.Matching.Edge.chain_fits
#print axioms HP.Matching.Edge.arity_arrows
#print axioms HP.Matching.Edge.shape_arity_bound
#print axioms HP.Matching.Edge.shape_chain_data
#print axioms HP.Matching.Edge.matched_stable
#print axioms HP.Matching.Edge.matchAt_spec
#print axioms HP.Matching.lift_iff
#print axioms HP.Matching.connect_under
#print axioms HP.Matching.connect_ok
#print axioms HP.Matching.related_iff
#print axioms HP.Matching.decideRelation
#print axioms HP.Matching.accurate
#print axioms HP.Matching.trial_iff
#print axioms HP.Matching.trial_same
#print axioms HP.Matching.test_same
#print axioms HP.Matching.sound
#print axioms HP.Matching.complete
#print axioms HP.Matching.test_iff
#print axioms HP.Matching.decideFixed
#print axioms HP.Matching.list_same
#print axioms HP.Matching.miss_same
#print axioms HP.Matching.miss_some
#print axioms HP.Matching.covers_iff
#print axioms HP.Matching.viaChildren_iff
#print axioms HP.Matching.counterexample_same
#print axioms HP.Matching.counterexample_iff
#print axioms HP.Matching.counterexample_some
#print axioms HP.Matching.decideCoverage

section
open HP.Decision HP.Tm HP.Fixed HP.Marker

-- The original order includes the widest tree even on early failure.
example (A : Ty) : Quick.counterexample A = Constraint.counterexample A :=
  (Quick.counterexample_same A).trans (Matching.counterexample_same A)
example (A : Ty) : Quick.viaChildren A = Matching.viaChildren A := Quick.viaChildren_same A
example (A : Ty) : Marker.counterexample A = Constraint.counterexample A :=
  (Marker.counterexample_same A).trans (Matching.counterexample_same A)
example (A : Ty) (j : Nat) (m : j ∈ indices (compact A)) :
    j < span A + (indices A).length := compact_bound m

-- The map need not be injective, so this implication has one direction.
example (A : Ty) (f : Nat → Nat)
    (g : ∀ j, f j = j ∨ (span A - 1 ≤ j ∧ span A - 1 ≤ f j))
    (h : ∀ t, Closed t → Hereditary t → Has [] t A) :
    ∀ t, Closed t → Hereditary t → Has [] t (Marker.rename f A) :=
  covers_rename g h
example (n s : Nat) : (∀ t, Closed t → Hereditary t → Has [] t (MarkerExample.target n s))
    ↔ s+1 = n := MarkerExample.universal_iff
example (n s : Nat) : Has [] MarkerExample.witness (MarkerExample.target n s) ↔ s+1 = n :=
  MarkerExample.witness_iff
example (k b : Nat) (h : ∀ A, span A = k+4 → ∀ f, Marker.Above b f →
    Marker.Covers A → Marker.Covers (Marker.rename f A)) : k+1 ≤ b :=
  MarkerExample.lower k h

-- The finite input, the quantified problem, and the returned witnesses.
example (P : Template) : P.tests.length = (span (P.eval []) - 1 + 1)^P.arity :=
  P.tests_size
example (P : Template) (xs : Args) (m : xs ∈ P.tests) :
    ∀ x ∈ xs, x ≤ P.cutoff + P.forms.length * P.forms.length := sample_bound m
example (ps : List Template) : Marker.failure ps = none ↔
    ∀ A, (∃ P ∈ ps, ∃ xs : List Nat, xs.length = P.arity ∧ A = P.eval xs) →
    ∀ t, Closed t → Hereditary t → Has [] t A := failure_iff
example (ps : List Template) (w : Failure) (h : Marker.failure ps = some w) :
    ∃ pre post, points ps = pre ++ w.point :: post ∧
    (∀ u ∈ pre, Marker.Covers u.target) ∧ Matching.counterexample w.point.target = some w.term :=
  failure_first h
example (ps : List Template) (w : Failure) (h : Marker.failure ps = some w) :
    Marker.Member ps w.point.target ∧
    (Closed w.term ∧ FiniteHP w.term ∧ ¬ Has [] w.term w.point.target) ∧ Normal w.term ∧
    ∃ u, w.term = lam u ∧ TreeAt (span w.point.target) (span w.point.target) 0 u :=
  failure_some h
example (ps : List Template) : growing ps = true ↔
    ∀ n, ∃ d, (∃ A path, Marker.Member ps A ∧ Proj path A (.p d)) ∧ n ≤ d := growing_iff
example (ps : List Template) : Marker.classify ps = .exact ↔
    ∀ t, Closed t → ((∀ A, Marker.Member ps A → Has [] t A) ↔ Hereditary t) := Marker.exact_iff
example (ps : List Template) (n : Nat) (h : Marker.classify ps = .extra n) :
    Covered ps ∧ Closed (Family.bad n) ∧ ¬ Hereditary (Family.bad n) ∧
    ∀ A, Marker.Member ps A → Has [] (Family.bad n) A := extra_some h

#guard Quick.counterexample (.arr .top (.q 0)) == some (lam (cap 0 1))
#guard Quick.counterexample (.arr .top (.arr .top .top)) == some identity
#guard Quick.counterexample (.arr (.arr .top .top) (.arr .top .top)) == none
#guard Marker.classify [] == .extra 0
#guard Marker.classify [.p ⟨7,[0,0]⟩] == .extra 8
#guard Marker.classify [.arr (.p ⟨0,[1]⟩) .top] == .extra 0
#guard Marker.classify [.meet (.p ⟨1,[0,2]⟩) .top] == .exact
#guard Marker.classify [.p ⟨0,[1]⟩,.q 0] == .missed ⟨⟨.q 0,[]⟩,identity⟩
end


#print axioms HP.Quick.cap_first
#print axioms HP.Quick.identity_second
#print axioms HP.Quick.counterexample_same
#print axioms HP.Quick.viaChildren_same
#print axioms HP.Marker.span_rename
#print axioms HP.Marker.trim_zero
#print axioms HP.Marker.trim_succ
#print axioms HP.Marker.trim_tags
#print axioms HP.Marker.trim_separate
#print axioms HP.Marker.trim_link
#print axioms HP.Marker.trim_small
#print axioms HP.Marker.trim_row
#print axioms HP.Marker.plain_rename
#print axioms HP.Marker.Above.down
#print axioms HP.Marker.Above.link
#print axioms HP.Marker.change_small
#print axioms HP.Marker.change_arr
#print axioms HP.Marker.Above.change_link
#print axioms HP.Marker.change_parts
#print axioms HP.Marker.Path.part
#print axioms HP.Marker.path_chain
#print axioms HP.Marker.path_small
#print axioms HP.Marker.small_demand
#print axioms HP.Marker.link_demand
#print axioms HP.Marker.Decl.path
#print axioms HP.Marker.start
#print axioms HP.Marker.Carry.app
#print axioms HP.Marker.Slots.push
#print axioms HP.Marker.children
#print axioms HP.Marker.block
#print axioms HP.Marker.tree
#print axioms HP.Marker.root
#print axioms HP.Marker.covers_rename
#print axioms HP.Marker.indices_rename
#print axioms HP.Marker.undo
#print axioms HP.Marker.compact_bound
#print axioms HP.Marker.name_above
#print axioms HP.Marker.restore_above
#print axioms HP.Marker.restore_name
#print axioms HP.Marker.compact_iff
#print axioms HP.Marker.checked
#print axioms HP.Marker.compact_same
#print axioms HP.Marker.counterexample_same
#print axioms HP.Marker.Form.cons
#print axioms HP.Marker.Form.plug_eval
#print axioms HP.Marker.crossing_eq
#print axioms HP.Marker.gap_ok
#print axioms HP.Marker.high_bounds
#print axioms HP.Marker.high_distinct
#print axioms HP.Marker.high_equal
#print axioms HP.Marker.Represents.low
#print axioms HP.Marker.Represents.high
#print axioms HP.Marker.sample_length
#print axioms HP.Marker.sample_exists
#print axioms HP.Marker.flat_length
#print axioms HP.Marker.sample_count
#print axioms HP.Marker.sample_bound
#print axioms HP.Marker.Represents.extend
#print axioms HP.Marker.Template.span_eval
#print axioms HP.Marker.Template.map_eval
#print axioms HP.Marker.Template.tests_size
#print axioms HP.Marker.Template.finite_iff
#print axioms HP.Marker.point_mem
#print axioms HP.Marker.member_of_point
#print axioms HP.Marker.points_iff
#print axioms HP.Marker.find_flat
#print axioms HP.Marker.visit_eq
#print axioms HP.Marker.probe_eq
#print axioms HP.Marker.probe_none
#print axioms HP.Marker.failure_eq
#print axioms HP.Marker.failure_iff
#print axioms HP.Marker.failure_first
#print axioms HP.Marker.failure_some
#print axioms HP.Marker.covers_iff
#print axioms HP.Marker.decideCoverage
#print axioms HP.Marker.dot_zero
#print axioms HP.Marker.dot_grows
#print axioms HP.Marker.Template.expose
#print axioms HP.Marker.Template.bound
#print axioms HP.Marker.ceiling_le
#print axioms HP.Marker.exposure_bound
#print axioms HP.Marker.growing_iff
#print axioms HP.Marker.accepts_bad
#print axioms HP.Marker.missed_iff
#print axioms HP.Marker.extra_some
#print axioms HP.Marker.exact_tests
#print axioms HP.Marker.exact_iff
#print axioms HP.Marker.decideExact
#print axioms HP.MarkerExample.chain_span
#print axioms HP.MarkerExample.chain_iff
#print axioms HP.MarkerExample.target_span
#print axioms HP.MarkerExample.coverage_iff
#print axioms HP.MarkerExample.witness_iff
#print axioms HP.MarkerExample.universal_iff
#print axioms HP.MarkerExample.separate
#print axioms HP.MarkerExample.rename_target
#print axioms HP.MarkerExample.lower

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in env.header.moduleNames, md in env.header.moduleData do
    if (`HP).isPrefixOf name then
      let mut n := 0
      for c in md.constNames do
        let deps ← collectAxioms c
        for dep in deps do
          unless allowed.contains dep do
            throwError "unexpected dependency in {c}: {dep}"
        n := n + 1
      IO.println s!"checked {name} {n}"
