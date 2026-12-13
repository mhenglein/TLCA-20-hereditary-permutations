# TLCA 20 · Type characterization of hereditary permutations

**[Read the paper (PDF)](paper.pdf)** · [Editable LaTeX](paper.tex) · [Lean proofs](HP.lean) · [Verification record](evidence/verification.json)

**Question.** Can types identify the closed lambda terms whose possibly infinite Böhm trees permute the arguments at every node?

**Answer.** Mariangiola Dezani-Ciancaglini posed [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). [Makoto Tatsuta](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf) proved that no effective finite proof system can do this with one type. In his system, requiring every marker $p_1,p_2,\ldots$ works. Lean verifies [both directions](HP/Characterization.lean) and the [non-enumerability obstruction](HP/Turing.lean). The negative proof uses self-quotation. [Sources and scope](sources.md) explain the formal model.

**New in this project.** Given a type, does every hereditary permutation have it? We now have a [verified decision procedure](HP/Decide.lean) for every marker-free type and a larger fragment. A failed test returns a closed finite counterexample. [The width bound](HP/Bounded.lean) is the maximum number of arrows along a path through the type.

**Remaining gap.** [The solver](HP/Extend.lean) handles some additional types and reports `unsupported` on unresolved inputs. The full problem remains open here. [One fixed target](HP/Need.lean) requires arbitrarily large intermediate types on successful examples. This rules out bounding every proof by the target alone.

## What the solver checks

Split outer intersections. Each exposed marker is allowed. Inside arrows, $p_1$ is allowed anywhere. Deeper markers are allowed when the path to them enters an odd number of arrow domains. Lean writes $p_{i+1}$ as `Ty.p i`. See [the algorithm and its limits](paper.pdf#page=15) and [executable examples](checks/Audit.lean) and the [comparison on 1,296 types](reviews/README.md#small-search-comparison).

For example, $X=\Omega\to q_0$ gives a type $X\to X$ of span two. The finite search checks at most four shapes. The swap $\lambda zxy.z\,y\,x$ refutes coverage. The search can grow very quickly.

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
