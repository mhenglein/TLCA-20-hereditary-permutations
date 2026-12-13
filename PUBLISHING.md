# TLCA 20 paper and verification policy

Maintain the Lean verification of both of Tatsuta’s results. Preserve the unrestricted decisions for universal coverage and finite lists of child demands. Keep matching and the symbolic checker in agreement at every width, including the order of returned counterexamples. The next research goal is to prune unresolved shapes and symbolic orders earlier when several uses share a binder. Preserve the full generator where the proof still needs it. Include timings for successful and failing inputs, including slowdowns. Keep separate the question of quantifying over arbitrary infinite type families. Preserve all existing proofs and author credits. Separate established results, open questions and ideas that still need proof.

## Standing publication requirements

- Apply this policy to the main paper, every companion and every appendix at each revision. Use [paper.tex](paper.tex) as the authoritative manuscript and keep the [primary PDF](paper.pdf), [standalone source package](paper-source.zip) and [reading guide](paper.html) current. Keep the public paths, anchors and direct README links stable.
- Use a single-column, 11 pt A4 LaTeX article with about 3 cm margins. Use Latin Modern or Computer Modern, black text on white, justified and indented paragraphs, restrained links, ordinary page numbers and natural pagination. Use conventional title, authorship, date, abstract, numbered sections and a bibliography. Avoid banners, fixed page layouts and decorative styling.
- State the results early and explain the ideas before the machinery. Use semantic environments for definitions, theorems, examples and proofs, mathematical notation, automatic labels, cross-references and citations. Use standard AMS packages, booktabs, microtype, hyperref and cleveref as appropriate. Keep implementation details and verified declaration links in an appendix or separate companion.
- Check the editable paper against the [original problem](https://tlca.di.unito.it/opltlca/opltlcasu27.html), primary sources, previous manuscript and exact Lean statements. Preserve all assumptions, examples, attribution, authorship, AI disclosure, negative results and verification evidence. Record independent mathematical, Lean and editorial review. Do not claim priority from a bounded search.
- Run `python3 scripts/check.py` after proof changes. Require exact axiom checks and clean kernel replay. Build with `python3 scripts/paper.py` in a single bounded job. The script uses an empty directory and includes the complete source in the ZIP file. Check the standalone build too. Inspect every rendered page, typography, equations, references, citations, fonts, links and warnings.
- Coordinate with current writers and check all branches, issues and pull requests before and after integration. Preserve work in progress. Never infer obsolescence from age alone. Keep unrelated material, secrets, third-party papers and build caches out of Git.
- Publish authorized revisions to the public default branch of [this repository](https://github.com/mhenglein/TLCA-20-hereditary-permutations). Confirm the commit, public files, PDF, sources and links against the reviewed bytes. Do not submit elsewhere, contact other researchers or change authorship without separate authorization.

## Matching checkpoint

[Proof commit c70c913b](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/c70c913b0b618fc3be1ba63c9da68894d594e6c8) contains the [decision procedures](HP/Matching.lean), [closed marker test](HP/HeadMatch.lean), [least link width](HP/Fan.lean), [concrete matching](HP/KeyMatch.lean), [symbolic matching](HP/Connect.lean) and [30 paired measurements](evidence/matching.md). Its [receipt](evidence/verification.json) covers 106 modules, 4,550 declarations and 539 exact axiom checks. See the [review](reviews/README.md#matching-the-children) and [paper history](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commits/main/paper.tex).

On 13 December 2026 the integration review found a single public branch, `main`, and no open issues or pull requests. No branch or issue needed cleanup. The [paper](paper.pdf) links directly to declarations at the proof commit. Keep publishing the editable LaTeX, PDF and ZIP together when updating any results.

## Constraint solver checkpoint

[Proof commit 13fecfb3](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/13fecfb3be9c559c6628257317155e5881ca7b58) contains the [solver](HP/Solver.lean), [symbolic typing](HP/Symbolic.lean), [exchange criterion](HP/SwapTest.lean) and [measurement suite](evidence/bench.md). The [verification receipt](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/13fecfb3be9c559c6628257317155e5881ca7b58/evidence/verification.json) covers 97 modules, 4,065 declarations and 460 exact axiom checks. See the [internal reviews](reviews/README.md#symbolic-marker-search) and the [publication history](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commits/main/paper.tex).

On 13 December 2026 the integration check found only public `main`, with no open issues or pull requests. There was nothing to delete or close. The paper revision pins its proof links to the commit above. The ZIP contains the standalone LaTeX and build command.

## Unrestricted coverage checkpoint

[Proof commit d20fdc11](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/d20fdc1149f653bede9cac881a2c0e9f73d65b1b) contains the [unrestricted theorem](HP/Universal.lean), the sharp width proof, the stronger marker implication and the three-demand example. [Its receipt](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/d20fdc1149f653bede9cac881a2c0e9f73d65b1b/evidence/verification.json) covers 85 modules, 3,553 declarations and 358 exact axiom checks. See [the internal review](reviews/README.md#unrestricted-coverage) and the [publication history](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commits/main/paper.tex). [This publication](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/909068b9b1abff0c6f0e0f6ec4a4c298ddef75d5) preceded the constraint solver.

On 13 December 2026 the integration review found only `main` and no open issues or pull requests. There was no branch or issue cleanup to perform. The standalone source ZIP contains the editable article and build instructions.

## Earlier joint coverage checkpoint

The [proof commit e37af115](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/e37af115c5b94045b38282e5d448e0010a17a72b) supplied the earlier article on joint coverage. [That verification record](https://github.com/mhenglein/TLCA-20-hereditary-permutations/blob/e37af115c5b94045b38282e5d448e0010a17a72b/evidence/verification.json) covers 73 modules. [The review notes](reviews/README.md#joint-coverage-and-the-two-reductions) distinguish the decision procedure from the reduction that applies to every target.
