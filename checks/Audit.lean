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
