# TLCA 20 · Type characterization of hereditary permutations

[Read the paper (PDF)](paper.pdf) · [Editable LaTeX](paper.tex) · [Offline HTML](paper.html)

**Lean verifies both results of Makoto Tatsuta.** No Turing machine recognizes exactly the hereditary permutations, even on closed inputs. No effective system of finite derivations can characterize them by one target type. In Tatsuta's system a closed term is a hereditary permutation exactly when it has **every** type $p_1,p_2,\ldots$.

The swap $\lambda z x y.z\,y\,x$ passes every test. Replacing $y$ with another $x$ passes the first test and fails the second. The second test checks that the children use the two binders once each. [See the worked derivation](proof.md#start-with-a-swap) and [the Lean examples](HP/Worked.lean).

[Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html) was submitted by Mariangiola Dezani-Ciancaglini and solved by Tatsuta. This project reconstructs the mathematics and verifies it in Lean 4. The negative proof uses self-quotation in place of Tatsuta's primitive recursive index construction. [The sources and scope](sources.md) distinguish the earlier results, this verification and the extensions on arbitrary type families and finite approximation.

**Further result.** No family of types in this system can pick out just the finite hereditary permutations by requiring all its members. Every type shared by all the finite examples also holds for all the infinite ones. The [finite approximation proof](coverage.md) explains why.

## Results

| Claim | Lean entry point |
|---|---|
| Any single tape machine fails on some closed term | [Turing.no_recognizer](HP/Turing.lean) |
| Neither the tree property nor its syntactically closed restriction is recursively enumerable | [Turing.not_recognizable and Turing.not_recognizable_closed](HP/Turing.lean) |
| No effective finite proof system works, even with an existential context | [Turing.Presentation.obstruction and fixed_type](HP/Turing.lean) |
| Both directions at each positive depth, for head evaluation and arbitrary beta reduction | [depth_iff and full_depth_iff](HP/Characterization.lean) |
| Every depth characterizes the tree property and gives the exact closed-input theorem | [characterization, tlca_iff and on_closed](HP/Characterization.lean) |
| A finite lambda term can pass all the tests and have an infinite tree | [infinite_all](HP/Characterization.lean) |
| A selection of the tests suffices exactly when the selected depths are unbounded | [subfamily_iff, p_exact and powers_iff](HP/Characterization.lean) |
| Every exact family of targets in the same system must expose unbounded markers by intersection projections | [Family.common_exact, necessary and family_iff](HP/Families.lean) |
| One finite example agrees on all judgments through a chosen rank | [finite_representative and approximation_iff](HP/FiniteCoverage.lean) |
| Finite and general hereditary permutations have the same common types | [common_iff, one_marker and no_family_for_fhp](HP/FiniteCoverage.lean) |
| Rank alone cannot bound width, and arrows alone can inspect deep chains | [arity_iff and next_width](HP/FiniteCoverage.lean) and [loop_iff](HP/ArrowDepth.lean) |

**A smaller family.** Taking $p_1,p_2,p_4,p_8,\ldots$ works. The original family is already effective. Doubling gives a sparse generator, and every bounded selection misses a closed counterexample. This gives no finite stopping rule.

**Can we replace the markers?** The [additional theorem](families.md) tests even arbitrary families of types in the same system. Assume every closed hereditary permutation has every target in the empty context. The converse holds exactly when intersection projections alone can recover markers at unbounded depths. Burying the markers under arrows cannot suffice. This extends the selection result. It makes no priority claim.

**Two conventions.** The Lean constructor `Ty.p d` means $p_{d+1}$. The property `Hereditary` concerns the Böhm tree, which can lose free variables by reduction. `TLCA` also requires closed input syntax. `FiniteHP` bounds the height of the tree.

## Read the argument

1. [Tree conditions, typing proofs and selections of depths](proof.md)
2. [Substitution, expansion and head normalization](metatheory.md)
3. [Tatsuta's negative argument and the formal diagonal proof](negative.md)
4. [Why arbitrary type families still need the markers](families.md)
5. [Finite approximation, the two counterexamples and the next decision problem](coverage.md)
6. [Independent internal reviews and remaining scope](reviews/README.md)

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with its bundled Lake, and Python 3.9 or later. The [manifest](lake-manifest.json) has no external packages. The proof library imports only Lean's Init and local modules. Run from this directory.

```sh
python3 scripts/check.py
```

The [check script](scripts/check.py) builds in a new directory inside `.work/`. It checks public statements and compares [115 exact axiom sets](checks/axioms.txt). It also checks every imported project declaration against the standard axiom allowlist. It replays every module, then runs `leanchecker --fresh` on the root module and its imported closure. This is Lean's bundled kernel replay. [The receipt](evidence/verification.json) contains the exact source hashes, toolchain revision, 33 modules and 1,559 declarations including generated ones.

Both main results, the powers-of-two theorem and the finite approximation theorem depend on `propext` and `Quot.sound`. Of the 115 named results, only `subfamily_iff`, `Family.necessary`, `Family.family_iff` and `Coverage.exact_iff` also use `Classical.choice`. There are no admissions or project-defined axioms.

For just the local build and statement checks use

```sh
lake build
lake env lean checks/Audit.lean
```

## Build the paper

The [editable source](paper.tex) includes its bibliography and layout. Use Tectonic 0.17.0 and Python 3.9 or later. From this directory run

```sh
python3 scripts/paper.py
```

The [build script](scripts/paper.py) compiles only the source in a new local folder, checks the log and replaces [paper.pdf](paper.pdf). The first build may need to fetch standard TeX packages. The command runs one job with a three-minute limit.

The separate HTML reading copy uses native MathML. Regenerate it with `python3 scripts/render.py` and Pandoc 3.11 after updating the Markdown chapters. The Lean checks do not need Pandoc or Tectonic. See [paper update requirements](PUBLISHING.md).

The proofs and exposition were developed with Codex. The reviews are internal. The further results carry no claim of mathematical priority.
