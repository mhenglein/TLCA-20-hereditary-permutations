# Contributing

This guide is for contributors working on this repository. Read `AGENTS.md` and
`README.md` for the problem scope, verification rules, and build commands.

## Propose and claim work

1. Check `README.md`, existing proofs/notes, and open issues before starting.
2. Open an issue describing the exact question, claim, or verification task and
   the files you plan to touch.
3. Work on a named branch rather than pushing unfinished work directly to
   `main`.

## Verify and integrate

Before opening a pull request or integrating into `main`, run the repository's
Lean build / verification checks (e.g. `lake build` or the commands listed in
`README.md`) and check formatting:

```sh
git diff --check
```

Record the exact checked revision, commands run, and any remaining limitations.
After integration into `main`, delete the merged remote branch
(`git push origin --delete <branch>`) and retire any superseded intermediate
branches.
