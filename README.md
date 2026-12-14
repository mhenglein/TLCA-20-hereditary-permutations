# TLCA 20 · Type characterization of hereditary permutations

**[Read the paper (PDF)](paper.pdf)** · [Editable LaTeX](paper.tex) · [Standalone source ZIP](paper-source.zip) · [Lean proofs](HP.lean) · [Verification record](evidence/verification.json)

**Question.** Can types identify the closed lambda terms whose possibly infinite Böhm trees permute the arguments at every node?

**Answer.** Mariangiola Dezani-Ciancaglini posed [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). [Makoto Tatsuta](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf) proved that hereditary permutations are not recursively enumerable. This rules out recognition by one type in any system of finite derivations with the effective presentation formalized here. In his system, requiring every marker $p_1,p_2,\ldots$ works. Lean verifies [both directions](HP/Characterization.lean) and the [non-enumerability obstruction](HP/Turing.lean). The negative proof uses self-quotation. [Sources and scope](sources.md) explain the formal model.

**Universal coverage.** [Theorem 20](paper.pdf#page=25) decides whether **every closed hereditary permutation has a given type** in Tatsuta’s system. Let $n$ be the maximum number of arrows on any path through that type. A failure has a closed normal counterexample of width and depth at most $n$, counting edges after the first lambda. The [width bound is sharp](HP/Sharp.lean).

[The Lean decision](HP/Universal.lean) also handles every finite list of alternative child requirements, including deep markers and negative tags. One small tree preserves all failures at once. To restore a longer tree, the proof [resizes both ends](HP/Retune.lean) of a marker witness together. The [worked example](HP/Trio.lean) needs three alternatives.

**New in [Theorem 29](paper.pdf#page=34).** [Matching](HP/Matching.lean) recovers the order from the heads of children in a closed normal marker abstraction or from the tags of two concrete types. It agrees with the [constraint solver](HP/Solver.lean) at every width and preserves the first counterexample. For two concrete endpoints, `Matching.related d X Y` decides the relation at depth `d` using [the least width for a related pair](HP/Fan.lean). The [30 paired benchmarks](evidence/matching.md) show lower medians in 18 cases. The six-argument reversal took 99 µs, down from 1.08 s. Both small coverage scans had higher medians.

**Infinite families.** The [14 December research note](templates.md) extends the published results. Lean now decides coverage for finitely many type shapes whose marker indices are nonnegative affine expressions in shared natural parameters. For each template of span $s$ with $r$ parameters, [the search](HP/Templates.lean) needs at most $\max(1,s)^r$ instances. A failure returns the parameters and the first closed normal counterexample for that type. [Exact characterization](HP/TemplateExact.lean) is decidable too. A covered family with bounded exposed markers comes with a closed nonmember it accepts.

For an arrow, [Quick](HP/Quick.lean) checks the widest tree and the identity in order before falling back to matching if needed. It preserves the exact first failure. The [small-scan profile](evidence/scan.md) found lower medians on both complete scans and a slowdown on the covered subset of the table scan. Neither small scan reaches marker matching.

**Limits.** The family decision fixes tags and allows a finite list of shapes. Arbitrary infinite families are outside its scope. The [optimal marker cutoff](templates.md#bounds-and-the-open-question) remains open. Unresolved shapes and symbolic matches can still require all orders. [Recognizing a permutation from a term](HP/Turing.lean) remains non-enumerable.

## Try the checker

Run `lake build` in the repository root. Save the example as `Example.lean` there and run `lake env lean Example.lean`.

```lean
import HP
open HP HP.Deep.Trio HP.Constraint.Example

#eval Matching.test eta (target 1 2 0 15)          -- true
#eval Matching.test eta (target 1 2 1 15)          -- false
#eval Matching.covers (Joint.goals D (demands 1))  -- true
#eval Matching.covers (Joint.goals D [W,R])        -- false
#eval Matching.viaChildren (Joint.encode D (demands 1)) -- true
#eval Matching.counterexample (Coverage.window 2) -- some term of width 3
#eval Marker.classify [.p ⟨1,[2]⟩]                 -- exact
#eval Marker.classify [.arr (.p ⟨0,[1]⟩) .top]    -- extra 0
```

Here `Ty.p i` means $p_{i+1}$. The first two calls check $\lambda f x.f x$ at a target that forces an exchange at $p_{16}$. [The exchange succeeds](HP/SwapTest.lean) at any marker above $p_1$ exactly when the three tags are distinct.

For the next three calls, the declaration is $D=(\Omega\to q_0)\cap (p_1\to q_9)$. The three demands are $\Omega\to\Omega\to\Omega$, $p_2$ and $p_1\to q_9$. They cover children with at least two arguments, unary children and the bare variable, respectively. [Each demand is necessary](coverage.md#three-essential-alternatives).

Use `Matching.miss` for a failing child and `Matching.counterexample` for a closed term. Both return `none` exactly on coverage. `Matching.viaChildren` uses [sibling tables](HP/Boxes.lean). For fixed-term typing, `Matching.test` is sound on any term and complete on beta-normal terms. The [list checker](HP/FixedDecision.lean) remains available for comparison.

The last two calls compare the even positive marker depths with markers hidden under arrows. The former characterize hereditary permutations. The latter accept [a closed nonmember](HP/Families.lean) even though the indices grow. Use `Marker.failure` for a failing instance, and see the [two-parameter example](templates.md) for a case where testing only 0 and 1 misses the failure.

[Every exact family](HP/Families.lean) must expose markers at unbounded depths. Powers of two suffice. [Finite approximation](HP/FiniteCoverage.lean) shows that simultaneous type requirements cannot select just the finite permutations.

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with Lake and Python 3.9 or later. The [manifest](lake-manifest.json) has no external packages. For the PDF use Tectonic 0.17.0. Run each command from the repository root.

```sh
python3 scripts/check.py
lake build
lake env lean -DwarningAsError=true checks/Samples.lean
lake env lean -DwarningAsError=true checks/FamilySamples.lean
python3 scripts/scan_profile.py
python3 scripts/matching.py
python3 scripts/bench.py
python3 scripts/paper.py
```

`scripts/check.py` builds in a temporary directory, runs [statement and example checks](checks/Audit.lean), compares [exact axiom sets](checks/axioms.txt) and replays the kernel including imports. `lake build` prepares the local imports for the [sample comparison](checks/Samples.lean) of the coverage algorithms on 1,296 targets. [Family samples](checks/FamilySamples.lean) check shared parameters, collisions and both kinds of counterexample. The timing scripts validate the recorded data and recompute medians. See [the small scans](evidence/scan.md#reproduce), [matching against constraints](evidence/matching.md#reproduce) and [constraints against lists](evidence/bench.md#reproduce).

`scripts/paper.py` builds the PDF and ZIP in one job with a three-minute limit. It may fetch standard TeX packages on first use. The ZIP includes the standalone command in `BUILD.txt`.

[Worked examples](proof.md) · [Substitution and expansion](metatheory.md) · [Diagonal proof](negative.md) · [Families](families.md) · [Finite approximation](coverage.md) · [Internal reviews](reviews/README.md) · [Publication checklist](PUBLISHING.md)

Codex developed the proofs and exposition. The reviews are internal. The additional results carry no claim of mathematical priority.
