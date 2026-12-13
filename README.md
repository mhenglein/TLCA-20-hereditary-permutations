# TLCA 20 · Type characterization of hereditary permutations

**[Read the paper (PDF)](paper.pdf)** · [Editable LaTeX](paper.tex) · [Lean proofs](HP.lean) · [Verification record](evidence/verification.json)

**Question.** Can types identify the closed lambda terms whose possibly infinite Böhm trees permute the arguments at every node?

**Answer.** Mariangiola Dezani-Ciancaglini posed [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). [Makoto Tatsuta](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf) proved that no effective finite proof system can do this with one type. In his system, requiring every marker $p_1,p_2,\ldots$ works. Lean verifies [both directions](HP/Characterization.lean) and the [non-enumerability obstruction](HP/Turing.lean). The negative proof uses self-quotation. [Sources and scope](sources.md) explain the formal model.

**New in this project.** Lean now [bounds all intermediate types](HP/Intermediate.lean) using the term and its target. This gives a [decision for any fixed beta-normal term](HP/FixedDecision.lean) in the empty context, with unrestricted markers.

**Coverage asks whether every hereditary permutation has a given type.** The [combined solver](HP/Positive.lean) decides this for all marker-free types, all intersection-free types and larger classes. On arbitrary types, [increasing the width](HP/Combined.lean) eventually finds a closed finite counterexample whenever one exists.

**Remaining gap.** We have a [height bound](HP/FiniteCoverage.lean). We still lack a stopping rule for all positive answers when a component combines negative intersections with deep positive markers.

## What the solver checks

Use `HP.Uniform.resolve n A`. It splits outer intersections. A component gets a conclusive answer if any of these tests applies.

- [Restrict markers](paper.pdf#page=15). Exposed markers and $p_1$ are allowed. Inside arrows, deeper markers must occur negatively.
- [Restrict intersections](paper.pdf#page=23). All intersections must occur positively. Markers are unrestricted.
- [Ignore the arguments](paper.pdf#page=25). An arrow passes a stronger test even with arbitrary arguments. This can work when neither of the first two tests applies.

A position is positive if its path enters an even number of arrow domains. Lean writes $p_{i+1}$ as `Ty.p i`. On unresolved components the solver can [search through width $n$](HP/WidthSearch.lean). `unsupported` leaves the question open. Witness lists and sets of trees can be very large.

For example, let $B=p_2\to\Omega\to\Omega$. The term $\lambda z x.z(\lambda u.x\,u)$ refutes $B\to B$. Adding $E=\Omega\to\Omega\to\Omega$ to the declaration makes $(B\cap E)\to B$ common, although $E\to B$ also fails. See the [proof](HP/Mixed.lean), [examples](coverage.md#combined-coverage-decision) and [regression checks](reviews/README.md#positive-intersections-and-arbitrary-arguments).

Two earlier deductions give context. [Every exact family](HP/Families.lean) must expose markers at unbounded depths, and powers of two suffice. [Finite approximation](HP/FiniteCoverage.lean) shows that no family of simultaneous type requirements can select only the finite permutations.

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with Lake and Python 3.9 or later. The [manifest](lake-manifest.json) has no external packages. For the PDF use Tectonic 0.17.0. Run each command from the repository root.

```sh
python3 scripts/check.py
python3 scripts/paper.py
```

The first command builds in a fresh directory, runs [statement and example checks](checks/Audit.lean), compares [exact axiom sets](checks/axioms.txt) and replays the kernel including imports. The second compiles only the LaTeX source, with its bibliography included. It runs one job with a three-minute limit and may fetch standard TeX packages on first use.

[Worked examples](proof.md) · [Substitution and expansion](metatheory.md) · [Diagonal proof](negative.md) · [Families](families.md) · [Finite approximation](coverage.md) · [Internal reviews](reviews/README.md) · [Publication checklist](PUBLISHING.md)

Codex developed the proofs and exposition. The reviews are internal. The additional results carry no claim of mathematical priority.
