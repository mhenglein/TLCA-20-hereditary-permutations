# TLCA 20 paper updates

Maintain the Lean verification of both of Tatsuta’s results and investigate coverage of individual types and families. Keep established results, project extensions and open questions separate.

- Use [paper.tex](paper.tex) as the single editable source. Compile the [main reading copy](paper.pdf) with `python3 scripts/paper.py`. Preserve both paths, the README links and the section links in the [reading guide](paper.html). Update technical notes when their claims or links change.
- Check the paper against the [question](https://tlca.di.unito.it/opltlca/opltlcasu27.html), prior work, exact Lean statements and [verification record](evidence/verification.json). Record review findings and limits.
- Run `python3 scripts/check.py` on changed proofs. Build the PDF from clean source with a single bounded job. Inspect pages, fonts, references and formulas. Check links against the files that will be published.
- Publish approved paper updates to the public default branch of [this project](https://github.com/mhenglein/TLCA-20-hereditary-permutations). Keep private material, scratch files, caches and other authors’ PDFs out. Confirm the remote commit and all files, then compare public PDF and LaTeX downloads with the reviewed bytes.
- Check branches, issues and pull requests before and after integration. Preserve ongoing and unmerged work. Never infer that work is obsolete from age alone.

## Combined coverage checkpoint

The [proof commit aba6ddcd](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/aba6ddcd527db12617ae9e198a9889828b2fd946) contains the exact sources checked in this update. The PDF links to those proofs by commit.

On 13 December 2026 the integration review found one branch, `main`, and no open issues or pull requests. The [commit history of the paper](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commits/main/paper.tex) records the exact publication revisions. The Markdown files are supporting proof notes. The previous HTML edition is now an index with links to the PDF and notes.

The joint term and target bound, the positive-intersection decision and the mixed example are verified. The [paper](paper.pdf#page=19) covers the full fixed-term decision and exhaustive search at each width. The [replay](evidence/verification.json) covers 58 modules. No branch deletion, issue closure or pull request integration was needed. The remaining goal is coverage of arbitrary mixed types. Study which alternative arrow domains have to be considered together. Keep the editable LaTeX and matching PDF together on public main at every paper update.
