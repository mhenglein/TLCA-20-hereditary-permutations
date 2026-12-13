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

## Additional review of arbitrary type families

Both reviewers separately checked the [extension](../families.md). The mathematical reviewer first identified the risk that unbounded arrow widths or nested intersections might encode all the missing tests. They then checked the proof against this possibility. The comparison width varies with the individual arrow, while the failing closed term stays fixed for all the targets.

The Lean reviewer checked [the weight bound](../HP/Width.lean), [transfer under marker introductions](../HP/Limits.lean) and [both implications for families](../HP/Families.lean). In particular, even a marker rule inside a typing cannot introduce an uncontrolled new binder on the unary chain. Its related types have the same weight and the old head bounds the result.

Neither reviewer found an outstanding defect in these statements. Both stressed the need for the coverage hypothesis. Unbounded exposed markers alone do not make every target valid on all hereditary permutations. The theorem concerns the empty context, all targets taken together and Tatsuta's exact rules. It makes no assertion about other calculi or about deciding coverage.

## Finite approximation and examples

The mathematical reviewer and the Lean reviewer independently checked the finite representative theorem, transfer to all common types, and the distinction between two examples. A loop without a first lambda fails the relevant arrow tests. A term producing endless lambdas without a head variable passes all the common arrows. The review ruled out using only exposed marker indices to bound every observation a type can make.

The uniform rank argument controls all judgments up to the chosen rank, including failures. The proof neither bounds the number of children nor establishes a minimal depth for each type. The necessity theorem for recognizing only the finite permutations quantifies over arbitrary sets of targets. Some intermediate lemmas allow open inputs, but their finite representatives are always closed. The comparison of the two classes uses the original closed-input convention.

See [the full argument](../coverage.md), [finite representatives](../HP/FiniteCoverage.lean) and [the arrow examples](../HP/ArrowDepth.lean).

## Width and decision procedure

The mathematical review checked the span induction, the first-marker row lemma and the finite criterion. The Lean review checked the traversal of permutations and child products and the proof for the [checker](../HP/Checker.lean). Its input theorem concerns the compact representatives used by the search. It does not cover all lambda terms.

The first-marker bound uses the old head variable. The mathematical review also checked the [second-marker obstruction](../HP/Need.lean). The lower bound quantifies over witnesses used in a complete typing of the displayed body. It does not quantify over isolated pairs of related types.

The initial dependency audit found classical choice in a library argument about deleting a label and in proofs of impossible cases. [Direct list arguments](../HP/Enumerate.lean) and explicit contradictions removed it. Of the 50 added [named checks](../checks/axioms.txt), only `family_decision` uses choice, through the earlier theorem about unbounded families.

The [solver](../HP/Extend.lean) distinguishes a finite counterexample from a type it cannot settle. Its unrestricted soundness and its completeness on the supported fragment have separate proofs. The full decision question remains open in this project.

## Small search comparison

Run `lake build` followed by `lake env lean checks/Samples.lean`. This separate [regression test](../checks/Samples.lean) constructs four atoms, all 16 arrows and all 16 intersections between the atoms. It then checks the 1,296 distinct arrows between members of this pool of 36 types.

| Method | Yes | Counterexample | Unsupported |
|---|---:|---:|---:|
| Fragment classifier | 67 | 701 | 528 |
| Solver with additional tests | 76 | 1,220 | 0 |

On every supported type, the two programs agreed with each other and with explicitly listing the shapes and using the same component checker. The explicit enumeration and the visitor share the permutation routine. These tests supplement the proof. They do not establish correctness independently or predict behavior on larger types. The sample only reaches span two. The test also checks an unsupported type of span three.
