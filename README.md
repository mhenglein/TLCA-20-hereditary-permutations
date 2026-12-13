# TLCA 20 · Type characterization of hereditary permutations

**Lean verifies both results of Makoto Tatsuta.** No Turing machine recognizes exactly the hereditary permutations, even on closed inputs. No effective system of finite derivations can characterize them by one target type. In Tatsuta's system a closed term is a hereditary permutation exactly when it has **every** type $p_1,p_2,\ldots$.

The swap $\lambda z x y.z\,y\,x$ passes every test. Replacing $y$ with another $x$ passes the first test and fails the second. The second test checks that the children use the two binders once each. [See the worked derivation](proof.md#start-with-a-swap) and [the Lean examples](HP/Worked.lean).

[Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html) was submitted by Mariangiola Dezani-Ciancaglini and solved by Tatsuta. This local project reconstructs the mathematics and verifies it in Lean 4. The negative proof uses self-quotation in place of Tatsuta's primitive recursive index construction. [The sources and scope](sources.md) distinguish the earlier results, this verification and the additional subfamily result.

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

**A smaller family.** Taking $p_1,p_2,p_4,p_8,\ldots$ works. The original family is already effective. Doubling gives a sparse generator, and every bounded selection misses a closed counterexample. The result concerns selections of these markers. It gives no finite stopping rule or claim of priority.

**Two conventions.** The Lean constructor `Ty.p d` means $p_{d+1}$. The property `Hereditary` concerns the Böhm tree, which can lose free variables by reduction. `TLCA` also requires closed input syntax. `FiniteHP` bounds the height of the tree.

## Read the argument

1. [Tree conditions, typing proofs and selections of depths](proof.md)
2. [Substitution, expansion and head normalization](metatheory.md)
3. [Tatsuta's negative argument and the formal diagonal proof](negative.md)
4. [Independent internal reviews and remaining scope](reviews/README.md)

## Reproduce

Use [Lean 4.33.1](lean-toolchain) with its bundled Lake, and Python 3.9 or later. The [manifest](lake-manifest.json) has no external packages. The proof library imports only Lean's Init and local modules. Run from this directory.

```sh
python3 scripts/check.py
```

The [check script](scripts/check.py) builds in a new directory inside `.work/`. It checks public statements and compares [69 exact axiom sets](checks/axioms.txt). It also checks every imported project declaration against the standard axiom allowlist. It replays every module, then runs `leanchecker --fresh` on the root module and its imported closure. This is Lean's bundled kernel replay. [The receipt](evidence/verification.json) contains the exact source hashes, toolchain revision, 28 modules and 1,335 declarations including generated ones.

Both main results and the powers-of-two theorem depend on `propext` and `Quot.sound`. Of the 69 named results, only the unrestricted subfamily equivalence also uses `Classical.choice`. There are no admissions or project-defined axioms.

For just the local build and statement checks use

```sh
lake build
lake env lean checks/Audit.lean
```

This is a private verification checkpoint. The reviews are internal. The new proofs do not imply a claim of mathematical priority.
