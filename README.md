# TLCA 20 · Type characterization of hereditary permutations

**[Read the paper (PDF)](paper.pdf)** · [Editable LaTeX](paper.tex) · [Standalone source ZIP](paper-source.zip) · [Lean proofs](HP.lean) · [Verification record](evidence/verification.json)

**Question.** Can types identify the closed lambda terms whose possibly infinite Böhm trees permute the arguments at every node?

**Answer.** Mariangiola Dezani-Ciancaglini posed [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). [Makoto Tatsuta](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf) proved that hereditary permutations are not recursively enumerable. This rules out recognition by one type in any system of finite derivations with the effective presentation formalized here. In his system, requiring every marker $p_1,p_2,\ldots$ works. Lean verifies [both directions](HP/Characterization.lean) and the [non-enumerability obstruction](HP/Turing.lean). The negative proof uses self-quotation. [Sources and scope](sources.md) explain the formal model.

**Universal coverage.** [Theorem 20](paper.pdf#page=25) decides whether **every closed hereditary permutation has a given type** in Tatsuta’s system. Let $n$ be the maximum number of arrows on any path through that type. A failure has a closed normal counterexample of width and depth at most $n$, counting edges after the first lambda. The [width bound is sharp](HP/Sharp.lean).

[The Lean decision](HP/Universal.lean) also handles every finite list of alternative child requirements, including deep markers and negative tags. One small tree preserves all failures at once. To restore a longer tree, the proof [resizes both ends](HP/Retune.lean) of a marker witness together. The [worked example](HP/Trio.lean) needs three alternatives.

**Verified constraint solver.** [Theorem 25](paper.pdf#page=30) replaces the explicit list of marker witnesses by [symbolic typing](HP/Symbolic.lean). Different uses of one binder share one assignment. [Both searches](HP/Solver.lean) keep the same first counterexample. On the [benchmarks](evidence/bench.md), median time for the encoded three-demand example at $p_8$ fell from 170 to 34 ms. Both scans of 1,296 small targets had higher medians.

**Limits.** The solver can still try many shapes and all orders of a list of children. The algorithm takes one type or a finite list. [Recognizing a permutation from a term](HP/Turing.lean) remains non-enumerable. Deciding each member of an arbitrary infinite family still leaves a universal quantifier and an unboundedness condition.

## Try the checker

Run `lake build` in the repository root. Save the example as `Example.lean` there and run `lake env lean Example.lean`.

```lean
import HP
open HP HP.Deep.Trio HP.Constraint.Example

#eval Constraint.test eta (target 1 2 0 15)          -- true
#eval Constraint.test eta (target 1 2 1 15)          -- false
#eval Constraint.covers (Joint.goals D (demands 1))  -- true
#eval Constraint.covers (Joint.goals D [W,R])        -- false
#eval Constraint.viaChildren (Joint.encode D (demands 1)) -- true
#eval Constraint.counterexample (Coverage.window 2) -- some term of width 3
```

Here `Ty.p i` means $p_{i+1}$. The first two calls check $\lambda f x.f x$ at a target that forces an exchange at $p_{16}$. [The exchange succeeds](HP/SwapTest.lean) at any marker above $p_1$ exactly when the three tags are distinct.

For the next three calls, the declaration is $D=(\Omega\to q_0)\cap (p_1\to q_9)$. The three demands are $\Omega\to\Omega\to\Omega$, $p_2$ and $p_1\to q_9$. They cover children with at least two arguments, unary children and the bare variable, respectively. [Each demand is necessary](coverage.md#three-essential-alternatives).

Use `Constraint.miss` for a failing child and `Constraint.counterexample` for a closed term. Both return `none` exactly on coverage. `Constraint.viaChildren` uses [sibling tables](HP/Boxes.lean). For fixed-term typing, `Constraint.test` is sound on any term and complete on beta-normal terms. The [list checker](HP/FixedDecision.lean) remains available for comparison.

[Every exact family](HP/Families.lean) must expose markers at unbounded depths. Powers of two suffice. [Finite approximation](HP/FiniteCoverage.lean) shows that simultaneous type requirements cannot select just the finite permutations.

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with Lake and Python 3.9 or later. The [manifest](lake-manifest.json) has no external packages. For the PDF use Tectonic 0.17.0. Run each command from the repository root.

```sh
python3 scripts/check.py
lake build
lake env lean checks/Samples.lean
python3 scripts/bench.py
python3 scripts/paper.py
```

`scripts/check.py` builds in a temporary directory, runs [statement and example checks](checks/Audit.lean), compares [exact axiom sets](checks/axioms.txt) and replays the kernel including imports. `lake build` prepares the local imports for the [sample comparison](checks/Samples.lean) of both unrestricted algorithms on 1,296 targets. `scripts/bench.py` checks the [published measurements](evidence/bench.csv) and recalculates medians. See [how to rerun the benchmarks](evidence/bench.md#reproduce).

`scripts/paper.py` builds the PDF and ZIP in one job with a three-minute limit. It may fetch standard TeX packages on first use. The ZIP includes the standalone command in `BUILD.txt`.

[Worked examples](proof.md) · [Substitution and expansion](metatheory.md) · [Diagonal proof](negative.md) · [Families](families.md) · [Finite approximation](coverage.md) · [Internal reviews](reviews/README.md) · [Publication checklist](PUBLISHING.md)

Codex developed the proofs and exposition. The reviews are internal. The additional results carry no claim of mathematical priority.
