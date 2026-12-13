# Internal review record

Two Codex reviewers worked separately from the proof authors. One checked the mathematics against the question and source. The other inspected the Lean definitions, proofs and assumptions. Both then reviewed the machine construction added in response. These are internal reviews. There has been no external peer review.

## Mathematical review

The first pass checked the distinguished root binder, the index shift below each group of lambdas, the permutation with multiplicities and the distinction between finite syntax and finite trees. The reviewer matched positive depth $n$ to Lean index $n-1$. They checked the separation of result tags, cancellation of unused domains and the use of compatible beta reductions. They found no mismatch in the two typing implications.

The reviewer stressed that the tree condition can hold when a free variable disappears on reduction. The [worked examples](../HP/Worked.lean) and [free_erasure](../HP/Characterization.lean) cover this distinction. The TLCA statement assumes a closed input.

## Lean review and response

The first pass checked self-quotation, the diagonal term, the finite interval lemma, separation of booleans and the compilation of finite proof search. It raised two questions.

1. Does a conventional machine recognizer supply the total lambda verifier used by the diagonal?
2. Can we get the local programs for proof search from enumerated syntax and rules?

The initial verifier formulation left these connections implicit. The [tape model](../HP/Tape.lean), [compiler](../HP/Compile.lean) and [presentation theorem](../HP/Turing.lean) now prove both. The compiler works for an arbitrary finite transition table. Three such tables describe legal judgments, finite rule instances and the target relation.

## Second pass

Both reviewers checked the encoding with trailing blank cells, bounded simulation, the common halting bound for the two rule tests and the separate witness for the target. They found no outstanding error within the stated model. The following limits matter.

- `no_recognizer` requires correctness only on closed inputs. `not_recognizable_closed` instead rules out a machine recognizing the conjunction of closure and the tree condition on all inputs.
- The proof goes from a tape recognizer to a lambda verifier. The reverse simulation and translations from other computation models are outside the proof.
- `Presentation.obstruction` applies unconditionally to each triple of tables. It constructs the local programs. To apply `fixed_type` to a separately specified calculus, one must identify its target judgments with the encoded presentation. There is no automatic encoder for arbitrary external definitions.
- Tatsuta's argument via positive primitive recursive functions is [explained separately](../negative.md#tatsutas-proof). Lean verifies the non-enumerability conclusion by a different proof.

The [statement checks](../checks/Audit.lean) and [kernel replay receipt](../evidence/verification.json) supply machine-checkable evidence alongside the reviews.
