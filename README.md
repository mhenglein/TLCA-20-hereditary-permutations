# TLCA 20 · Type characterization of hereditary permutations

**[Read the paper (PDF)](paper.pdf)** · [Editable LaTeX](paper.tex) · [Standalone source ZIP](paper-source.zip) · [Lean proofs](HP.lean) · [Verification record](evidence/verification.json)

**Question.** Can types identify the closed lambda terms whose possibly infinite Böhm trees permute the arguments at every node?

**Answer.** Mariangiola Dezani-Ciancaglini posed [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). [Makoto Tatsuta](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf) proved that hereditary permutations are not recursively enumerable. This rules out recognition by one type in any system of finite derivations with the effective presentation formalized here. In his system, requiring every marker $p_1,p_2,\ldots$ works. Lean verifies [both directions](HP/Characterization.lean) and the [non-enumerability obstruction](HP/Turing.lean). The negative proof uses self-quotation. [Sources and scope](sources.md) explain the formal model.

**What is new here.** We [proved the worked example](HP/Shape.lean) for every marker depth. We also [reduced coverage of an arbitrary type](HP/Reduction.lean) to one question. Given a declaration and a finite list of demands, does every possible child meet at least one demand? The successful demand can depend on the child. [The converse](HP/Embed.lean) encodes each such list as a single type.

**What Lean decides.** The [child decision](HP/Alternatives.lean) works for four explicit sign conditions. It accepts arbitrary demands if the declaration is marker-free or a single marker. [The sibling test](HP/Boxes.lean) keeps the same arrow choice for all children. The [combined decision](HP/Evidence.lean) also covers the earlier marker-free and positive-intersection classes. [Typing a fixed beta-normal term](HP/FixedDecision.lean) in the empty context is decidable at every target.

**Remaining gap.** We have no general stopping rule for positive answers to the unrestricted one-child question. For arbitrary targets, [increasing the width](HP/Combined.lean) finds a closed finite counterexample whenever one exists.

## Try the checker

```lean
import HP
open HP HP.Joint
#eval assess (choice 1)       -- some true
#eval combined 0 (choice 1)   -- some true
```

`Ty.p i` denotes marker $p_{i+1}$. In the [example](coverage.md#why-several-alternatives-can-be-necessary), $B=p_2\to\Omega\to\Omega$ and $T=(\Omega\to\Omega)\to\Omega\to\Omega$. A head of type $B\cap T$ can use $B$ for a variable child and $T$ for a lambda child. The type $(B\cap T)\to B$ therefore covers all permutations.

`assess` tests the finite tables of demands. `combined n A` tries the earlier tests and width $n$ first. Both return `some true` for coverage, `some false` for failure and `none` when unresolved. To obtain a counterexample term, use [the width search](HP/WidthSearch.lean). The finite lists can grow quickly.

Two earlier deductions give context. [Every exact family](HP/Families.lean) must expose markers at unbounded depths, and powers of two suffice. [Finite approximation](HP/FiniteCoverage.lean) shows that no family of simultaneous type requirements can select only the finite permutations.

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with Lake and Python 3.9 or later. The [manifest](lake-manifest.json) has no external packages. For the PDF use Tectonic 0.17.0. Run each command from the repository root.

```sh
python3 scripts/check.py
python3 scripts/paper.py
```

The first command builds in a fresh directory, runs [statement and example checks](checks/Audit.lean), compares [exact axiom sets](checks/axioms.txt) and replays the kernel including imports. The second builds the PDF and ZIP from the self-contained LaTeX source. The ZIP includes the standalone command in `BUILD.txt`. It runs one job with a three-minute limit and may fetch standard TeX packages on first use.

[Worked examples](proof.md) · [Substitution and expansion](metatheory.md) · [Diagonal proof](negative.md) · [Families](families.md) · [Finite approximation](coverage.md) · [Internal reviews](reviews/README.md) · [Publication checklist](PUBLISHING.md)

Codex developed the proofs and exposition. The reviews are internal. The additional results carry no claim of mathematical priority.
