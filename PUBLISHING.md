# TLCA 20 paper updates

The research goal is to verify both of Tatsuta’s results and investigate which families of types suffice. Keep reproductions, extensions and open questions separate.

Every paper update must include the following work.

- Keep the editable [LaTeX source](paper.tex), compiled [PDF](paper.pdf) and [reading copy](paper.html) in step. Keep the source and PDF links in the [README](README.md).
- Check the paper against the [original question](https://tlca.di.unito.it/opltlca/opltlcasu27.html), attribution, exact Lean statements and current [verification receipt](evidence/verification.json). Record review findings and any unverified steps.
- Run the proof checks from a clean source copy when the formalization changes. Build the PDF from clean source with the README command. Use one bounded TeX job. Inspect all pages and check the links, formulas, fonts and references.
- Include only this project’s own work. Exclude local caches, temporary files and other authors’ PDFs.
- Publish approved paper revisions to the public default branch of [the project repository](https://github.com/mhenglein/TLCA-20-hereditary-permutations). Check that the public source, PDF, commit and README links match the reviewed files before marking the update complete.

The current research question is whether a bound on the number of children at each node, together with the height bound, makes coverage of one type decidable. No such general algorithm is claimed.
