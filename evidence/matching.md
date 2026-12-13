# Matching against the constraint solver

Matching had the lower median in 18 of 30 paired cases. It won all seven rounds on 15 cases. On the six-domain reversal its median was 98.67 µs, versus 1.08 s for the previous solver. Both coverage scans and both encoded three-demand cases had **higher** medians with matching. Results varied with system load.

[Driver](../checks/MatchBench.lean) · [480 measurements in pairs](matching.csv) · [Separate control](repeated.csv) · [Validation](../scripts/matching.py) · [Agreement at every width](../HP/Matching.lean)

## Reproduce

Use Lean 4.33.1 with one worker. From the repository root the first command checks the published data and prints the medians. To measure again, run the remaining commands sequentially. Substitute a local timeout command if needed.

```sh
python3 scripts/matching.py
export LEAN_NUM_THREADS=1
mkdir -p .work/timings
lake build
lake env lean -DwarningAsError=true checks/Samples.lean
timeout -k 5 190 nice -n 12 lake env lean -DwarningAsError=true --run checks/MatchBench.lean 7 > .work/timings/matching.csv
timeout -k 5 60 nice -n 12 lake env lean -DwarningAsError=true --run checks/MatchBench.lean 7 double-p2 --matching > .work/timings/repeated.csv
python3 scripts/matching.py .work/timings/matching.csv .work/timings/repeated.csv
```

For the separate, time-limited full negative test, use

```sh
timeout -k 3 20 nice -n 12 lake env lean -DwarningAsError=true --run checks/MatchBench.lean 0 double-p2 --constraints
```

On the measurement host this **process** exited with status 124 and no completed measurement. That limit includes startup. We give the baseline no elapsed time or speed ratio for this control. The matching test rejected in all eight runs, with a measured median of 9.50 µs after warm-up. The paired `double-w2` case instead tests both implementations at exactly width two.

## Method

We ran the Lean evaluator on 13 December 2026 on a shared Apple M4 Max, arm64 macOS 15.7.9. The baseline is [Constraint.test](../HP/Symbolic.lean) and [its two coverage routines](../HP/Solver.lean), unchanged since [9708e58](https://github.com/mhenglein/TLCA-20-hereditary-permutations/commit/9708e58846f773fadc5e9c8749b94a3e32db49ed). We used both implementations in one process. The earlier [list-versus-constraint measurements](bench.md) are a separate run.

Each pair had one warm-up round numbered zero, followed by seven timed rounds. Constraints ran first on even rounds. The driver used `IO.monoNanosNow` to time each batch of calls and checked the total count before emitting each row. Input preparation, startup and printing are outside the clock. Medians use elapsed nanoseconds divided by the batch size and by 1,000. A win means a smaller time in the same round. Medians compare the two samples separately. For example, on the direct scan matching won four rounds yet its median was higher.

## Median microseconds per invocation

| Case | Constraints | Matching | Wins out of 7 | Result |
|---|---:|---:|---:|---|
| eta-p1 | 17.34 | 2.91 | 7 | yes |
| eta-p8 | 29.73 | 5.28 | 7 | yes |
| double-p1 | 28.90 | 6.75 | 7 | yes |
| double-w2 | 4,415.24 | 12.12 | 7 | no |
| closed-2 | 275.13 | 9.57 | 7 | yes |
| closed-3 | 2,204.79 | 11.59 | 7 | yes |
| closed-4 | 4,250.17 | 17.57 | 7 | yes |
| old-free | 40.51 | 13.86 | 7 | yes |
| shared-yes | 48.26 | 76.21 | 3 | yes |
| shared-no | 277.73 | 362.49 | 2 | no |
| fallback | 30.00 | 34.11 | 2 | yes |
| mixed | 40.94 | 46.69 | 1 | yes |
| late | 23.21 | 39.50 | 1 | yes |
| symbolic | 537.35 | 288.49 | 4 | yes |
| symbolic-no | 284.48 | 474.24 | 5 | no |
| self-app | 4.90 | 6.65 | 1 | no |
| unmarked | 30.44 | 34.38 | 5 | yes |
| flip-p16 | 548.74 | 343.21 | 4 | yes |
| reverse-3 | 491.12 | 85.17 | 7 | yes |
| reverse-4 | 2,745.79 | 111.40 | 7 | yes |
| reverse-5 | 121,037.21 | 91.17 | 7 | yes |
| reverse-6 | 1,083,112.29 | 98.67 | 7 | yes |
| missing-6 | 1,309,973.46 | 77.71 | 7 | no |
| nested-4 | 156,508.53 | 1,633.81 | 7 | yes |
| overlap-4 | 72,693.50 | 46.59 | 7 | no |
| need-3 | 306.10 | 245.41 | 4 | yes |
| direct-1296 | 34,668.83 | 44,826.75 | 4 | 76 |
| tables-1296 | 1,887.62 | 1,913.38 | 3 | 76 |
| trio-2 | 225,444.54 | 230,894.71 | 3 | yes |
| trio-8 | 482,336.04 | 574,911.92 | 2 | yes |

## Inputs and limits

- `eta` is $\lambda f x.f\,x$. The first two rows ask for marker types directly. The three `closed` rows use all of the indicated binders in reverse introduction order. The two `double` rows use the innermost of two binders twice. [The proof](../HP/HeadMatch.lean) shows exactly why depth matters.
- `old-free` uses an older declaration and ignores the binder. `shared` repeats the binder at two compatible or incompatible demands. `late` determines the endpoint after an earlier compound argument. `fallback` and `mixed` retain the previous generator because of an unresolved route. The latter also has a determined but unsuccessful alternative.
- `symbolic` tests an inner marker on a type supplied by an outer marker. `symbolic-no` tries a conflicting inner demand at width one. The two width-specific trials are the only paired rows that do not use the full checker or a complete coverage routine. `unmarked` is an arrow-only control. `self-app` has an unbalanced head.
- `flip`, `reverse` and `missing` use the [exchange term](../HP/SwapTest.lean) against a type that asks for a link. One side lists distinct tags in increasing order, the other reverses them. The missing case replaces the last domain by a new tag. `nested` replaces each domain by a one-arrow chain with fresh tags. `overlap` changes the last chain to repeat another child's tag and break the matching. `need-3` uses the earlier [width example](../HP/Need.lean).
- Each pool call counts accepted targets among all 1,296 arrows on the 36 types generated by four atoms and their binary arrows and intersections. Direct search and tables each accepted 76. `trio` tests the [three-demand encoding](../HP/Trio.lean) through the tables.

The six-domain reversal ranged from 0.770 to 1.514 seconds on the baseline and 84 to 460 µs with matching. The host was busy. The results measure these implementations on these inputs, including search order and startup of each check. They do not isolate each change or bound worst-case cost. In particular, unresolved routes and symbolic edges may still explore factorially many choices.

## SHA-256

```text
af308c71e50808a79d500fcdf349395f911bb0c69f57926ec917b6acffe98dce  checks/MatchBench.lean
a6a79970f218202199c35c7ce2937ca8a222cda3696a8404d47b0b692a08f370  evidence/matching.csv
dd641e9c8bc72ca14ff3f62048752113d39a130de434ba180e4da28199f7bd4e  evidence/repeated.csv
d15a46ab70c8b00feb04ecf01c8b085e30f5184afcfa19fe1f38386ad7b4bde0  scripts/matching.py
```
