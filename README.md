# TLCA 20 · Type characterization of hereditary permutations

**[Read the paper (PDF)](paper.pdf)** · [Editable LaTeX](paper.tex) · [Lean proofs](HP.lean) · [Verification record](evidence/verification.json)

**Question.** Can types identify the closed lambda terms whose possibly infinite Böhm trees permute the arguments at every node?

**Answer.** Mariangiola Dezani-Ciancaglini posed [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). [Makoto Tatsuta](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf) proved that no effective finite proof system can do this with one type. In his system, requiring every marker $p_1,p_2,\ldots$ works. Lean verifies [both directions](HP/Characterization.lean) and the [non-enumerability obstruction](HP/Turing.lean). The negative proof uses self-quotation. [Sources and scope](sources.md) explain the formal model.

**New in this project.** Lean now [bounds all intermediate types](HP/Intermediate.lean) using the term and its target. This gives two algorithms.

- [Decide a single typing](HP/FixedDecision.lean) of any finite beta-normal term in the empty context. Every marker depth and polarity is allowed.
- [Search for coverage failures](HP/WidthSearch.lean) at any supplied width. Increasing the width eventually finds a closed finite counterexample whenever one exists. The [worked example](paper.pdf#page=22) resolves a type the earlier solver left open.

**Remaining gap.** The search has a [height bound](HP/FiniteCoverage.lean). We still need a stopping rule for positive answers on arbitrary types. We have a [complete decision](HP/Decide.lean) for all marker-free types and a larger fragment. Its [width bound](HP/Bounded.lean) is the maximum number of arrows along a type path.

## What the solver checks

Split outer intersections. Each exposed marker is allowed. Inside arrows, $p_1$ is allowed anywhere. Deeper markers are allowed when the path to them enters an odd number of arrow domains. Lean writes $p_{i+1}$ as `Ty.p i`. See [the earlier algorithm and its limits](paper.pdf#page=15) and [executable examples](checks/Audit.lean) and the [comparison on 1,296 types](reviews/README.md#small-search-comparison).

For example, $X=\Omega\to q_0$ gives a type $X\to X$ of span two. The finite search checks at most four shapes. The swap $\lambda zxy.z\,y\,x$ refutes coverage. The search can grow very quickly.

For deeper markers, [`Fixed.investigate A n`](HP/WidthSearch.lean) tries the earlier solver and then searches through width $n$ on unresolved inputs. `unsupported` means the question is still open at that budget. See the [Lean examples and costs](coverage.md#typing-and-search-for-arbitrary-targets).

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
