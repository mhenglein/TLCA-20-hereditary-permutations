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

The [solver](../HP/Extend.lean) distinguishes a finite counterexample from a type it cannot settle. Its unrestricted soundness and its completeness on the supported fragment have separate proofs. This checkpoint left the full decision question open. The [unrestricted proof](#unrestricted-coverage) below resolves it.

## Small search comparison

Run `lake build` followed by `lake env lean checks/Samples.lean`. This separate [regression test](../checks/Samples.lean) constructs four atoms, all 16 arrows and all 16 intersections between the atoms. It then checks the 1,296 distinct arrows between members of this pool of 36 types.

| Method | Yes | Counterexample | Unsupported |
|---|---:|---:|---:|
| Fragment classifier | 67 | 701 | 528 |
| Solver with additional tests | 76 | 1,220 | 0 |

On every supported type, the two programs agreed with each other and with explicitly listing the shapes and using the same component checker. The explicit enumeration and the visitor share the permutation routine. These tests supplement the proof. They do not establish correctness independently or predict behavior on larger types. The sample only reaches span two. The test also checks an unsupported type of span three.

## Normal terms and unrestricted markers

Two further internal, read-only reviews examined the [proof revision](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/577a326b067be0de51238fb6ffb1b2e0073c11ab). They covered the mathematics and the Lean integration separately. Neither review was an external peer review or a separate kernel run.

- The mathematical review checked the common list of protected arrow keys and the distinction between terminal tags and positions. Two rows ending in the same tag can have different lengths. [Thinning](../HP/Short.lean) uses positions on such rows. Distinct terminal tags are used to count retained siblings only at higher levels under separation.
- The Lean review checked enumeration in both directions, the rejection of heads without a tag, replay, normal representatives and visitor completeness. It requested clarity about the cost estimate. [The neutral component proof and lambda proof](../HP/Replay.lean) give the local breadth-dependent cost in `together` and `intro_plan`. The common interface then uses the uniform upper bound `price`.
- [The derivation result](../HP/Intermediate.lean) promises one bounded proof when a normal term has the given type in the empty context. Arbitrary derivations may contain redundant intersections. The Boolean test needs no proof to run, but the completeness theorem assumes normality. The Lean index `Ty.p d` means relation depth `d+1`.
- [The width search](../HP/WidthSearch.lean) finds any existing failure at some finite width. It does not turn a single passing width into a general decision. The width-one example in the paper is among the [executable checks](../checks/Audit.lean).

The clean audit and both kernel passes checked 52 modules and 2,523 declarations. None of the 35 additional named axiom reports uses classical choice. The earlier 1,296-type comparison gave the same counts after generalizing the permutation generator.

## Positive intersections and arbitrary arguments

The internal reviews covered the [single list of domains](../HP/Rigid.lean), the [wide node and induction on the span budget](../HP/Uniform.lean), and the [combined decision](../HP/Positive.lean). The exact test uses the compact family at span $n$, with width at most $n$ and height at most $n+1$. This proves a coverage result. It does not give agreement with each individual tree on all such types.

The [arbitrary-argument test](../HP/Ignore.lean) is sufficient for coverage and exact for its stronger property. The two separate declarations in [the mixed example](../HP/Mixed.lean) fail individually for every marker. The combined arrow is outside both polarity conditions for marker levels two and above. The [combined failure theorem](../HP/Combined.lean) is unconditional. A conclusive positive answer at a fixed budget is guaranteed on the sufficient domain `available`.

The [regression test](../checks/Samples.lean) checked the combined solver against the previous solver on all 1,296 earlier types. The answer classes matched. It also compared four shapes at each of six markers, from $p_2$ through $p_7$. The earlier solver left all 24 unresolved. At general search budget zero the combined solver accepted 12, refuted six and left six unresolved. These are targeted examples, not a performance sample.

At that checkpoint the audit covered 58 modules and 2,705 declarations. All 29 additional named results avoided classical choice. There were 229 named checks.

## Joint coverage and the two reductions

The mathematical review checked [the example](../HP/Shape.lean), simultaneous preservation for all four sign conditions, the child-to-parent step and the reverse encoding. One representative must work for every request on a given child. The budget depends on the list. We clarified the transfer from finite normal children back to infinite trees and the distinction between a bound on witnesses and a bound on failures.

A separate Lean review traced the reindexing, empty cases, shared arrow choice, binder orders and oracle hypotheses. It identified stale verification evidence and classical dependencies in a draft. We replaced the relevant arithmetic simplifications with direct inequalities and constructor arguments. The fresh replay supersedes the draft evidence. Every one of the 59 added named checks uses at most `propext` and `Quot.sound`. Five earlier family results still use `Classical.choice`.

[The audit](../checks/Audit.lean) checks the exact quantifiers for the list decision and the full reduction. [The samples](../checks/Samples.lean) still pass on the 1,296 previous targets. At six marker levels, the table procedure returns three positive answers and one negative answer per group of four. It accepts all six instances of the worked example. The two-column tests reject the diagonal rows and accept the four-row completion. The extra negative tag example passes even though the whole arrow fails the direct sign test. These are program evaluations. The general proofs supply their correctness hypotheses.

[The proof revision](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/e37af115c5b94045b38282e5d448e0010a17a72b) passed fresh replay on Lean 4.33.1 for 73 modules, 3,196 declarations and [288 named axiom sets](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/e37af115c5b94045b38282e5d448e0010a17a72b/checks/axioms.txt). The [receipt](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/e37af115c5b94045b38282e5d448e0010a17a72b/evidence/verification.json) includes 79 input hashes. The unconditional reduction requires a correct answer for every finite list under one declaration. The actual decision is complete on its stated domain. It reports unresolved cases explicitly, and a table verdict alone does not return a counterexample term.

## Article and reproducibility checks

The article keeps the previous 15 numbered results, all eight references and the public PDF path. The new proofs are in Sections 9.4–12. All declaration links now appear in the verification appendix. The conversion retained the earlier inline mathematics, with an automatic end-of-proof symbol and a realigned span display. We inspected all 28 pages and checked the standalone source package against the PDF. These are internal reviews.

The independent article review found all 121 earlier declaration links in the appendix alongside 30 new ones. We narrowed the introduction to the finite-table presentation used by the proof, identified the project on the title page and retained the existing credit and disclosure in Section 13.

## Unrestricted coverage

The [proof revision](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/d20fdc1149f653bede9cac881a2c0e9f73d65b1b) removes the sign conditions for the new one-way transfer. The earlier two-way result and the original algorithms remain available. The new proof never bounds a successful witness by the target alone.

### Lean and mathematical checks

An independent internal reader checked the new Lean statements against the typing rules and tree definition. The review followed the de Bruijn shifts, the permutation in both orders, the two budgets, the row and tag cases and the transfer through neutral components. The public theorems quantify over arbitrary targets and finite lists. They take no marker restriction, no external decision procedure and no hypothesis that the transfer works.

The reader asked for an explicit depth convention. The revised theorem counts edges below the first lambda. A variable also represents a node of arity zero with any remaining depth allowance. The review checked the three arity cases of the [worked example](../HP/Trio.lean), the failure of all three proper two-demand sublists and the sharp width family.

A second independent internal reader compared Section 13 with the formal proofs. We clarified the local cutoff at a child, the variable bound by a marker, the transport of the permutation and the induction on the neutral spine. The marker corollary now gives the truncation to depth zero explicitly. These were changes to the exposition. The proof revision already handled these cases.

### Reproduction and article checks

The [clean replay](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/d20fdc1149f653bede9cac881a2c0e9f73d65b1b/evidence/verification.json) covers 85 modules, 3,553 declarations and 358 named dependencies. All 70 new named checks use at most `propext` and `Quot.sound`. The five older uses of `Classical.choice` in the named checks concern family criteria. We checked the [regressions](../checks/Samples.lean) with warnings as errors. The direct and table decisions agreed with the earlier total answers on all 1,296 types in that pool. A slow test on a failed deep marker led to a proved shortcut for the widest first sample. Replaying the committed proof archive regenerated the same verification receipt. The example count uses the recurrence in Section 13.3 and is separate from the kernel verification.

In a fresh archive, we confirmed that the audit's temporary build does not supply local imports for the samples. The README and appendix now include `lake build` before the sample command. We ran both the sample comparison and the README example in the fresh checkout. The example returned `true`, `false`, `true` and a counterexample of width three.

The revised article preserves the earlier statements, examples, 151 declaration links and eight references. It adds 33 declaration links. We checked every rendered page, the embedded fonts, section references, local links and the standalone build. The source archive reproduces the 33-page PDF byte for byte with Tectonic 0.17.0. The paper and reviews are internal work, with no external peer review or claim of priority.

## Symbolic marker search

The [solver revision](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/13fecfb3be9c559c6628257317155e5881ca7b58) replaces the concrete alphabet and witness lists in the recommended typing and coverage procedures. The earlier algorithms remain available as baselines.

An independent internal mathematical and Lean review examined [elimination](../HP/TagStore.lean), allocation and shared valuations, the order of both projections, separation across children, hints and the passage from bounded derivations to the unrestricted [coverage tests](../HP/Solver.lean). A second pass checked the necessary head condition, permutation traversal with duplicates, exchange criterion and benchmark boundaries. The reviewer found no soundness or completeness defect. We clarified the older list algorithm in Sections 7 and 8. The head test is only a necessary condition. Even with early exit, the solver can try factorially many orders.

The [clean audit](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/13fecfb3be9c559c6628257317155e5881ca7b58/evidence/verification.json) covers 97 modules, 4,065 declarations and 460 exact axiom checks. We removed indirect uses of choice found during development. Of the 102 added named checks, 17 require no axioms, 20 use only `propext` and 65 use `propext` and `Quot.sound`. The five previous named dependencies on `Classical.choice` are unchanged. Both kernel replays passed. The committed archive matched all 103 input hashes.

A clean build of that archive passed [the samples](../checks/Samples.lean) with warnings as errors. On 1,296 targets, the Boolean answers and first counterexamples agreed pointwise. The six README evaluations gave five alternating Booleans starting with `true`, then a width-three counterexample. We reran all 34 case and algorithm combinations once from the archive and checked the answers against the recorded warm-ups. The [timing data](../evidence/bench.md) include two slower scans and six solver-only cases. Wall-clock measurements and pool counts are separate from the proofs.

The [benchmark validator](../scripts/bench.py) rejected copies with a missing round, a duplicate row, a wrong result and a zero duration. We recomputed the medians and compared every pair in the article against the [raw batches](../evidence/bench.csv). The table scan on small inputs had higher median time with constraints, even though it ran faster in four of the seven paired rounds.

A separate internal reader read the mathematics before examining all 12 new modules and the benchmark evidence. They asked us to distinguish a symbolic pair passed to the continuation from the concrete pair in the logical conclusion of [the generation theorem](../HP/Generate.lean). Section 14.1 now gives the exact predicate after valuation, and Lemma 27 quantifies over concrete types. This reflects the two different uses in [the generator specification](../HP/Pattern.lean).

The 37-page article preserves all earlier theorem, lemma, proposition, corollary, definition, example and proof environments and all eight bibliography entries. The declaration guide has 221 links to the audited revision, including all 184 former entries. We checked each source line and PDF link, rendered and inspected all pages, and checked the affected pages again after edits. The standalone ZIP rebuilt the PDF byte for byte with Tectonic 0.17.0. The paper, formalization and reviews are internal work.

## Matching the children

The [matching revision](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/c70c913b0b618fc3be1ba63c9da68894d594e6c8) refines [the earlier constraint solver](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/9708e58846f773fadc5e9c8749b94a3e32db49ed). The unrestricted theorem and Tatsuta's characterization are unchanged. This is internal review, separate from external peer review.

Two independent internal readers examined the mathematics before opening the implementation. The proof review checked isolation and cancellation of unused domains, the converse construction, multiset matching, lifting through valuations and fallback. It found no soundness defect. In response we named both optional-result equalities in the appendix, linked the definition of the least width and made the all-routes condition explicit.

The editorial review checked the mathematical scope and the 30 paired cases. It recommended repeating the closedness, normality and depth hypotheses in Proposition 30 and stating the positive length in the reversal example. We made both changes. The reader also flagged the previous paper, proof links and receipt still present during review. The publication uses the new proof pin throughout the LaTeX and PDF and checks the matching source archive.

The first axiom pass revealed an indirect use of classical choice through a library permutation theorem. The [index test](../HP/HeadMatch.lean) now consumes one index at a time using cancellation. [The concrete proof](../HP/KeyMatch.lean) recovers the exact ordered list. [The symbolic proof](../HP/Connect.lean) lifts the order of occurrences through an arbitrary valuation. [The audit](../checks/Audit.lean) checks a continuation that forces backtracking, a false identification of separated names, repeated and nested tags, duplicate top domains, width failure and repeated child indices.

A clean build on Lean 4.33.1 checked 4,550 declarations and 539 named axiom sets. The original 460 sets agree byte for byte. Each of the 79 additions uses at most `propext` and `Quot.sound`. The initial time limit expired during replay after the build and audit passed. We reran the checker on a copy of that fresh build after comparing all inputs. Kernel replay covered 106 modules and the imported closure in a fresh environment. [The receipt](../evidence/verification.json) records hashes for 112 inputs. We checked the hashes against a Git archive of the proof commit.

[The sample comparison](../checks/Samples.lean) checks both coverage decisions and exact first counterexamples on 1,296 targets. It also compares 36 nested terms at three widths and two marker levels. [The benchmark validator](../scripts/matching.py) checks all 480 records in the paired run plus eight matching-only control observations. We tested rejection of missing, duplicated, reordered and incorrect records. The full repeated-child control reached the 20-second process limit on the baseline and was excluded from the pairs.

The revised article retains every earlier theorem, proposition, lemma, corollary, definition, example and proof environment, every citation and all eight bibliography entries. The guide preserves the previous 221 declaration targets and adds 33. We checked the page references, declaration links and timings, inspected all 41 pages and verified a byte-identical rebuild of the standalone source with Tectonic 0.17.0.

## Normal spine draft

We compared the separate `NormalCheck.lean` draft (SHA-256 `6112595508b52005573e4455d0b5e4895ccd166c7fa0f748fbbf0a8b4bd58c36`) with the matching revision. We ran Lean 4.33.1 on a byte-identical copy. We left the original in place and imported no draft code.

* The induction in `Neutral.apps_var` fixes the head before applying the next argument. [Normality](../HP/Track.lean) and [the existing closure lemmas](../HP/Trees.lean) already cover this result. Appending the last argument gives a direct version with ordinary list membership below.
* The proposed `component_iff` fails for a whole intersection. The empty [projection](../HP/Meta.lean) selects the intersection itself, but a search for leaves skips it. The draft includes the top type among its leaves. [The checker](../HP/Checker.lean) discharges top separately. The corrected equivalence below characterizes projection to a target that occurs in its own list of required components.
* The draft uses reflexivity for an equality that needs a proof about the application spine. It also skips marker introduction on lambdas. The last example checks the identity at the first marker using [the verified checker](../HP/Matching.lean).

We found no missing dependency of the decision proof. These examples are separate checks outside the declaration counts above. After `lake build`, save the block as `SpineCheck.lean` and run `lake env lean -DwarningAsError=true SpineCheck.lean`.

```lean
import HP
open HP HP.Fixed HP.Decision HP.Tm

example (i m : Nat) (ts : List Tm) (h : ∀ t ∈ ts, Normal t) :
    Headed (apps (var i) ts) ∧ Normal (apps (var i) ts) ∧
    Normal (lams m (apps (var i) ts)) := by
  have v : Headed (apps (var i) ts) ∧ Normal (apps (var i) ts) := by
    induction ts using snocInd with
    | nil => exact ⟨trivial,trivial⟩
    | snoc ts a ih =>
      have u := ih (fun _ p => h _ (List.mem_append_left _ p))
      rw [apps_single]
      exact ⟨trivial,u.1,u.2,h a (by simp)⟩
  exact ⟨v.1,v.2,normal_lams m v.2⟩

example : Proj [] (.meet .top .top) (.meet .top .top) := .nil
example : Ty.meet .top .top ∉ parts (.meet .top .top) := by decide

example (C A : Ty) :
    A ∈ parts C ↔ A ∈ parts A ∧ ∃ p, Proj p C A := by
  constructor
  · induction C with
    | top => intro h; cases h
    | q | p | arr =>
      intro h
      cases List.mem_singleton.mp h
      exact ⟨List.mem_cons_self,[],.nil⟩
    | meet X Y x y =>
      intro h
      rcases List.mem_append.mp h with a | b
      · obtain ⟨m,p,g⟩ := x a
        exact ⟨m,_,.fst g⟩
      · obtain ⟨m,p,g⟩ := y b
        exact ⟨m,_,.snd g⟩
  · rintro ⟨m,p,g⟩
    induction g with
    | nil => exact m
    | fst _ ih => exact List.mem_append_left _ (ih m)
    | snd _ ih => exact List.mem_append_right _ (ih m)

example : Has [] (lam (var 0)) (.p 0) := Matching.sound (by decide)
```

## Affine marker families

On 14 December 2026 separate internal readers reviewed the mathematics, Lean statements, scan measurements and [research note](../templates.md). This work extends the matching checkpoint locally. The published manuscript and its pinned proof links have not changed.

### Scope and proof review

We compared the question with [TLCA 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html) and the marker rule and characterization with [Tatsuta, Definition 5.1 and Theorem 5.2](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf#page=7). The new question quantifies over closed hereditary permutations for a given family of targets. Tatsuta's result characterizes terms using the full marker family. The distinction also matters for [Vial's infinitary derivations](https://doi.org/10.4230/LIPIcs.FSCD.2019.33). A bounded literature search combining both spellings of hereditary permutations with coverage, marker families, type checking, cofinality and Lean did not turn up the affine decision. The term [semilinear](https://www.csa.iisc.ac.in/~deepakd/atc-common/ginsburg-spanier-PJM-1966.pdf#page=2) describes the explicit base and period vectors. No priority or external peer review is claimed.

One reader checked tag separation under trimming, the two binder budgets, the row and clash cases, and the [lower-bound family](../HP/MarkerExample.lean). Their suggestion to use the cap test at the root gave the sharper $s-1$ cutoff. Allowing the observation tree to exceed the budget throughout the induction would be unsound. At budget zero, trimming the old declaration $\Omega\to q_0$ to $q_0$ loses the typing of $\lambda x.z\,x$ at the first marker. The final [transport](../HP/MarkerTransfer.lean) uses the cap condition only at the root.

A second reader checked the affine recursion, the order of the visitor, recovery of the original assignment, and both ways of failing exactness. We reused `Constraint.scan_same` in [the compaction proof](../HP/MarkerNames.lean) and made the one-way effect of merging distinct names explicit. An editorial pass checked the final guarded cutoff, the lower bound, clamping of negative crossings at zero, and the meaning of “first”. One regression now uses a map that fixes every low index even outside the example's support.

### Replay and computation

The [fresh receipt](../evidence/verification.json) covers 114 modules, 5,131 declarations and 120 input hashes on Lean 4.33.1. Both kernel replays passed. All 539 earlier [dependency reports](../checks/axioms.txt) are unchanged. Of 97 additions, three use no axioms, 24 use only `propext`, and 70 use `propext` and `Quot.sound`. The [family samples](../checks/FamilySamples.lean) also check that every one of the 581 declarations in the eight new modules uses at most those two axioms, including private and generated declarations. Early drafts had indirect dependencies on classical choice through arithmetic proofs and instance selection. Direct inequalities and an explicit lawful equality instance removed them.

The original [1,296 targets](../checks/Samples.lean) agreed on exact failures with both shortcuts. Additional cases cover success and failure beyond the first two samples. The family tests compare the collision example with its arithmetic criterion at 64 points, check the representative conditions for 256 input pairs at each of six cutoffs, and exercise an offset of $10^{12}$. Both documentation examples ran with warnings as errors. These evaluations supplement the proofs.

The [scan profile](../evidence/scan.md) records both runs, including warm-ups and the slower covered subset. Each of the 624 data rows passed the [validator](../scripts/scan_profile.py). The readers traced the absence of marker matching in that pool and checked the equality proof for [Quick](../HP/Quick.lean). Timing on a shared host gives no general speed guarantee.

**Open.** At span $s\ge4$ the uniform marker cutoff lies between $s-3$ and $s-1$. The next test is whether every substitution allowed at $s-2$ preserves coverage of every common type. The procedure does not decide arbitrary families or term recognition.
