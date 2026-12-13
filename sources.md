# Sources and scope

Checked on 13 December 2026.

## The question and solution

- Mariangiola Dezani-Ciancaglini submitted [TLCA Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html) in 2006. The [standalone statement](https://tlca.di.unito.it/opltlca/problem20.pdf) marks the problem solved. It asks about closed terms and their possibly infinite Böhm trees.
- Makoto Tatsuta, [Types for Hereditary Permutators](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf), NII-2007-010E, November 2007. This is the full primary text used for the mathematical reconstruction. The [NII report list](https://www.nii.ac.jp/TechReports/public_html/index-e.html) gives the record. The PDF read here has SHA-256 `a3bb4a9fb44b0d93ba28a029ab17bd875bb8733e28a215fb9786d1f14082149d`.
- Tatsuta's [LICS 2008 publication](https://doi.org/10.1109/LICS.2008.18), pages 83-92, is the result credited by TLCA. See also the [conference archive](https://lics.siglog.org/archive/2008/index.html) and [Tatsuta's summary](https://www.nii.ac.jp/userimg/openhouse/214_tatsutaE.pdf). The publisher's full text was unavailable in this search. Section and theorem numbers in this project refer to the NII version.

| NII text | Verification here |
|---|---|
| Definitions 2.1-2.3, schemes in 4.1 and Lemma 4.2 | [Term syntax](HP/Syntax.lean), [head evaluation](HP/Head.lean), [tree condition](HP/Tree.lean), [compatible reduction](HP/Full.lean) |
| Proposition 3.5 and Theorem 3.6 | [Written check of the positive primitive recursive index argument](negative.md#tatsutas-proof). [Lean proves the non-enumerability conclusion by self-quotation and tape simulation](HP/Turing.lean) |
| Theorem 3.7 | [Finitary inference with arbitrary finite premise lists](HP/Rules.lean) and [three recursively enumerable relations](HP/Turing.lean) |
| Definition 5.1 and Theorem 5.2 | [Types, relation and rules](HP/Types.lean) and [both implications](HP/Characterization.lean) |
| Propositions 6.4, 6.6 and the head normalization argument in 6.7-6.11 | [Reduction](HP/Meta.lean), [expansion](HP/Expansion.lean) and [logical relation](HP/WeakNormalization.lean) |
| Lemmas 6.14-6.15 and Proposition 6.16 | [Tag separation](HP/Colors.lean) and [soundness](HP/Read.lean) |
| Lemma 7.1 and Proposition 7.2 | [Construction using fresh tags and subject expansion](HP/Build.lean) |

The Lean development checks the two requested results. It does not attempt every auxiliary assertion in the paper. In particular, there is no Lean reconstruction of Proposition 3.5, the specific universal primitive recursive evaluator, or the final example's classification up to beta equality. The alternative diagonal proof needs none of them. The formalization uses finite lambda terms with de Bruijn indices. It does not prove a general translation theorem for named syntax, a general standardization theorem, or equivalence among all models of computation.

## Related work

- [Dezani-Ciancaglini (1976)](https://doi.org/10.1016/0304-3975%2876%2990085-2) and [Bergstra and Klop (1980)](https://doi.org/10.1016/0304-3975%2880%2990032-8) are earlier sources on invertibility and hereditary permutations. Finite hereditary permutations have finite Böhm trees. Invertibility results for different lambda theories are outside this verification.
- Pierre Vial, [Sequence Types for Hereditary Permutators](https://doi.org/10.4230/LIPIcs.FSCD.2019.33), FSCD 2019, [Theorem 34](https://drops.dagstuhl.de/storage/00lipics/lipics-vol131-fscd2019/LIPIcs.FSCD.2019.33/LIPIcs.FSCD.2019.33.pdf#page=15). Vial uses a single distinguished type with an approximability condition on potentially infinite derivations. This explains how a single type can work when finite proofs are no longer required.
- Antonio Bucciarelli, Arturo De Faveri, Giulio Manzonetto and Antonino Salibra, [Groups and Inverse Semigroups in Lambda Calculus](https://arxiv.org/abs/2602.05654), 2026. [Definition 9](https://arxiv.org/pdf/2602.05654#page=7) gives the coinductive tree condition and defines FHP by the additional finiteness requirement. Their inverse semigroup and invertibility results address a different question.
- Thorsten Altenkirch, [Hereditary permutations for simple types revisited](https://arxiv.org/abs/2611.26507), November 2026. The proof concerns typed isomorphisms using beta-normal, eta-long terms. The present problem includes finite untyped syntax whose tree can be infinite.

## Search for a prior formalization

A bounded search of the local checkout and GitHub's indexed Lean code found no matching implementation. The four GitHub code searches used `HereditaryPermutator`, `HereditaryPermutation`, the phrase `hereditary permutators` and `Tatsuta`. Each queried up to ten Lean files and returned zero results. Web searches combined both spellings with Lean, TLCA, formalization, proof assistants and Vial. Searches for cofinal or sparse families returned the depth characterization and Vial's related work. Index and naming limits preclude an absence or priority claim.

The proofs and notes here were developed locally by Codex with separate internal review passes. No prior Lean proof was found to pin. The supplied development has its own [toolchain pin](lean-toolchain) and [replay evidence](evidence/verification.json). The exact subfamily criterion follows from the finite scheme method.

## Further question about arbitrary targets

The [additional family theorem](families.md) is separate from the proofs attributed to Tatsuta. It allows any set of target types in the original system and studies the markers reachable by intersection projections. We checked the report and searched for discussions of necessary marker types, unbounded families, arrow targets and intersection types for hereditary permutators. We did not find this criterion in the sources reviewed. We make no claim of priority or of a result for other assignment systems, extra subtyping rules or infinite derivations.

The [finite approximation and arrow examples](coverage.md) are further deductions in the same assignment system. We also searched for related rank bounds, finite approximants, common types of finite hereditary permutations and type characterizations of infinite permutations. The finite-depth schemes in Tatsuta and Vial are important background. The uniform statement here concerns agreement on *all* types up to a given rank, including negative judgments. The bounded search gives no basis for claiming priority.

## Width and the coverage problem

The coverage question fixes one type and quantifies over all closed hereditary permutations. Tatsuta's original characterization fixes a term and quantifies over the markers. These questions have different inputs.

[Sections 6 and 7.1](paper.pdf#page=12) give the project's span bound, search, first-marker lemma and necessary witness sizes for the second marker. The program uses the original finite rules. It does not use a subtyping rule, a change of calculus or an infinite derivation. We searched for decision procedures for common types of hereditary permutations, including finite permutations and intersection type checking. We make no priority claim. The search cost recurrence is a mathematical count of choices, separate from the Lean proof of exhaustiveness.

[Sections 7.2–8](paper.pdf#page=16) give a further project result. The normal-term algorithm decides a fixed assignment in the empty context, with unrestricted markers. The coverage search fixes a type, uses the rank bound and enumerates normal counterexamples by width. These are different claims from the characterization and non-enumerability results credited to Tatsuta. The search is an executable Lean function for each width, with a proof that some width finds any existing failure. We have no separate translation of this search into the tape machine model used for the negative theorem.

[Section 9](paper.pdf#page=19) extends the coverage decision to positive intersections and gives a separate exact test for arbitrary arguments. Both results use the original typing rules and the earlier finite approximation. The width theorem concerns universal coverage. The stronger test quantifies over open arguments as well. These are deductions of the project. The literature search described above does not establish priority for them.

[Sections 10–12](paper.pdf#page=22) give the simultaneous compression result, the decision for admissible child requests, and the two reductions between arbitrary coverage and alternatives for one declaration. These are further results of this project in the same rules. The project makes no claim of priority. The two reductions by themselves need a decision for one of the problems.

[Section 13](paper.pdf#page=25) supplies that decision for both problems by restoring a successful typing from a bounded tree. The [two algorithms](HP/Universal.lean), the [sharpness and depth results](HP/Sharp.lean) and the [three-demand example](HP/Trio.lean) are project deductions. Tatsuta supplied the typing calculus and original characterization. The bound concerns the size of a failing tree. It does not bound all the witnesses of successful derivations independently of their terms. No priority claim is made.

## Symbolic marker search

[Section 14](paper.pdf#page=30) gives an alternative implementation of the project’s fixed-term and coverage tests in Tatsuta’s calculus. It adds [equation elimination](HP/TagStore.lean), [generation with constraints](HP/Generate.lean), [head restrictions](HP/HeadGuard.lean) and a [proof of agreement](HP/Solver.lean). The [exchange criterion](HP/SwapTest.lean) follows from the original rules. We make no claim of priority for constraint solving or for these deductions.

The [benchmarks](evidence/bench.md) measure the Lean evaluator. The timing and counting arguments are separate from the machine-checked proofs. The checker avoids enumeration of concrete tags. The remaining choices of shapes and orders can be expensive.

## Matching the children

[Section 15](paper.pdf#page=34) refines the preceding algorithm. The [closed marker test](HP/HeadMatch.lean) follows the active-prefix and separation argument used to verify Tatsuta's correspondence. The [exact width of a given link](HP/Fan.lean) is separate from the bound on the size of a failing tree. The [matching theorem](HP/Matching.lean) relates implementations at every width. These are project deductions within the same type system. They do not change the attribution of Problem 20.

The [comparison with the symbolic solver](evidence/matching.md) includes a separate time-limited control. Its timings are observations from one shared machine. The [Lean tests](checks/Samples.lean) and theorem proofs are independent of the measured times.
