# TLCA 20 paper and verification policy

Maintain the Lean verification of both of Tatsuta’s results. Continue work on universal type coverage. Treat the unrestricted one-child problem with one declaration and finitely many alternative demands as the next research target. Preserve all existing proofs and author credits. Separate established results, open questions and ideas that still need proof.

## Standing publication requirements

- Apply this policy to the main paper, every companion and every appendix at each revision. Use [paper.tex](paper.tex) as the authoritative manuscript and keep the [primary PDF](paper.pdf), [standalone source package](paper-source.zip) and [reading guide](paper.html) current. Keep the public paths, anchors and direct README links stable.
- Use a single-column, 11 pt A4 LaTeX article with about 3 cm margins. Use Latin Modern or Computer Modern, black text on white, justified and indented paragraphs, restrained links, ordinary page numbers and natural pagination. Use conventional title, authorship, date, abstract, numbered sections and a bibliography. Avoid banners, fixed page layouts and decorative styling.
- State the results early and explain the ideas before the machinery. Use semantic environments for definitions, theorems, examples and proofs, mathematical notation, automatic labels, cross-references and citations. Use standard AMS packages, booktabs, microtype, hyperref and cleveref as appropriate. Keep implementation details and verified declaration links in an appendix or separate companion.
- Check the editable paper against the [original problem](https://tlca.di.unito.it/opltlca/opltlcasu27.html), primary sources, previous manuscript and exact Lean statements. Preserve all assumptions, examples, attribution, authorship, AI disclosure, negative results and verification evidence. Record independent mathematical, Lean and editorial review. Do not claim priority from a bounded search.
- Run `python3 scripts/check.py` after proof changes. Require exact axiom checks and clean kernel replay. Build with `python3 scripts/paper.py` in a single bounded job. The script uses an empty directory and includes the complete source in the ZIP file. Check the standalone build too. Inspect every rendered page, typography, equations, references, citations, fonts, links and warnings.
- Coordinate with current writers and check all branches, issues and pull requests before and after integration. Preserve work in progress. Never infer obsolescence from age alone. Keep unrelated material, secrets, third-party papers and build caches out of Git.
- Publish authorized revisions to the public default branch of [this repository](https://github.com/mhenglein/TLCA-20-hereditary-permutations). Confirm the commit, public files, PDF, sources and links against the reviewed bytes. Do not submit elsewhere, contact other researchers or change authorship without separate authorization.

## Joint coverage checkpoint

The [proof commit e37af115](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/e37af115c5b94045b38282e5d448e0010a17a72b) supplies the source and exact declaration lines linked from the article. [The verification record](evidence/verification.json) covers 73 modules. [The review notes](reviews/README.md#joint-coverage-and-the-two-reductions) distinguish the decision procedure from the reduction that applies to every target.

On 13 December 2026 the integration review found only `main`, with no open issues or pull requests. No cleanup of branches or issues was necessary. The [paper history](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commits/main/paper.tex) records the publication commits. Other Markdown files contain supporting proof notes.
