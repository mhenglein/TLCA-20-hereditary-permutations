# TLCA 20 paper updates

Maintain the Lean verification of both of Tatsuta’s results and investigate coverage of individual types and families. Keep established results, project extensions and open questions separate.

- Use [paper.tex](paper.tex) as the single editable source. Compile the [main reading copy](paper.pdf) with `python3 scripts/paper.py`. Preserve both paths, the README links and the section links in the [reading guide](paper.html). Update technical notes when their claims or links change.
- Check the paper against the [question](https://tlca.di.unito.it/opltlca/opltlcasu27.html), prior work, exact Lean statements and [verification record](evidence/verification.json). Record review findings and limits.
- Run `python3 scripts/check.py` on changed proofs. Build the PDF from clean source with a single bounded job. Inspect pages, fonts, references and formulas. Check links against the files that will be published.
- Publish approved paper updates to the public default branch of [this project](https://github.com/mhenglein/TLCA-20-hereditary-permutations). Keep private material, scratch files, caches and other authors’ PDFs out. Confirm the remote commit and all files, then compare public PDF and LaTeX downloads with the reviewed bytes.
- Check branches, issues and pull requests before and after integration. Preserve ongoing and unmerged work. Never infer that work is obsolete from age alone.

## Coverage checkpoint

The [proof commit 1c82c038](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/1c82c038fc5dbef720a490a5cfa1826550a5a611) contains the exact sources checked in this update. The PDF links to those proofs by commit.

On 13 December 2026 the integration review found one branch, `main`, and no open issues or pull requests. The [commit history of the paper](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commits/main/paper.tex) records the exact publication revisions. The Markdown files are supporting proof notes. The previous HTML edition is now an index with links to the PDF and notes.

The remaining research problem is full coverage with deeper positive markers inside arrows. A possible next step is to bound intermediate types using both the finite candidate and the target. This would still leave the width of counterexamples to address.
