# Working rules for TLCA 20

The repository is the shared record of the proofs, checks, and manuscript.
Keep claims, formal proofs, scripts, and paper sources aligned and reproducible.

## Verification and review

- Run the repository's Lean build and verification scripts after edits and
  record the checked revision, commands, and results.
- Keep claims, theorem statements, and manuscript prose strictly aligned with
  what is proved and checked; state remaining limitations explicitly.
- Do not commit temporary build artifacts, third-party texts, or private data.
- Publication to another service, contacting researchers, or changing
  authorship requires separate authorization.

## Collaboration and branch hygiene

- Work on a named branch (and separate worktree when running parallel tasks)
  rather than pushing unfinished work directly to `main`.
- Coordinate non-trivial changes via GitHub issues and release ownership
  explicitly when stopping or handing off.
- Do not overwrite another worker's branch or force-push shared history.

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
