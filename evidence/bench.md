# Constraint solver measurements

On the deep examples the solver avoided building large concrete witness lists. It also took longer on both scans of the small pool. These are local measurements on selected inputs. Lean proves agreement independently of the clock.

[Driver](../checks/Bench.lean) · [All 264 batches, including warm-ups](bench.csv) · [Validator and medians](../scripts/bench.py) · [Agreement proofs](../HP/Solver.lean)

## Reproduce

From the root, use the pinned Lean 4.33.1 toolchain. The first command below just checks the published data. To measure again, use separate files and combine them as shown. Run sequentially.

```sh
python3 scripts/bench.py
export LEAN_NUM_THREADS=1
mkdir -p .work/timings
lake build
lake env lean -DwarningAsError=true checks/Samples.lean
nice -n 12 lake env lean -DwarningAsError=true --run checks/Bench.lean 7 > .work/timings/all.csv
nice -n 12 lake env lean -DwarningAsError=true --run checks/Bench.lean 3 tag-2 > .work/timings/control.csv
tail -n +2 .work/timings/control.csv >> .work/timings/all.csv
python3 scripts/bench.py .work/timings/all.csv
```

The driver also accepts individual case names after the round count. The validator requires the full combined suite. A changed answer, missing round, duplicate measurement or unexpected batch size fails the check.

## Method

Measurements on 13 December 2026 used Lean's evaluator on a shared Apple M4 Max, arm64 macOS 15.7.9, with one Lean worker at reduced priority. Each case ran once for warm-up (round zero), then seven times, or three times for the separate `tag-2` control. In each paired round the first algorithm alternated. The driver used `IO.monoNanosNow` around a batch of complete calls, including evaluation and counting the results. It checked the total before writing each row. Startup, input preparation and printing are outside the clock. Divide elapsed nanoseconds by batch size and by 1,000 before taking the median over timed rounds.

The [fixed-term baseline](../HP/FixedDecision.lean) first tries width one and two tag names, then its full width and alphabet. [The new test](../HP/Symbolic.lean) tries width one with symbolic names, then its full width. For coverage the [original](../HP/Universal.lean) and [new](../HP/Solver.lean) procedures use the same tree order and terminal shortcuts. No measurement isolates the effect of a single optimisation.

## Median microseconds per call

| Case | Original | Constraints | Expected result |
|---|---:|---:|---|
| eta-p1 | 83.25 | 50.59 | yes |
| eta-p8 | 16,039.65 | 25.52 | yes |
| short-tag | 434.89 | 28.87 | yes |
| tag-200 | 5,787.05 | 19.74 | yes |
| separated | 79.15 | 33.37 | yes |
| inner-head | 1,752.93 | 2.43 | no |
| shared-yes | 26.21 | 22.10 | yes |
| shared-no | 2,113.71 | 39.83 | no |
| self-app | 908.62 | 3.40 | no |
| direct-1296 | 8,755.46 | 9,379.62 | 76 of 1,296 |
| tables-1296 | 1,328.71 | 1,780.38 | 76 of 1,296 |
| trio-2 | 39,455.75 | 35,657.46 | yes |
| trio-8 | 170,367.71 | 33,978.33 | yes |
| tag-2 | 2,139,709.46 | 26.96 | yes |

- `eta` tests $\lambda f x.f x$ at the indicated marker. Write $K=\lambda f x.f$. The types for `short-tag`, `tag-2` and `tag-8` are $q_i\to p_2$ for $K$, with $i=0,2,8$ respectively. The `tag-200` goal is $q_{200}\to p_1$.
- For `separated` and `collision`, $K$ has target $(q_1\to q_j)\to p_2$ with $j=0,1$ respectively. The result tag must avoid the domain tag. The `inner-head` and `self-app` tests reject $\lambda f x.x$ and $\lambda x.x x$ at $p_2$ and $p_1$ respectively.
- In the shared tests $\lambda f x.f x x$ is checked at $(q_i\to q_0\to q_0)\to p_1$. The same $x$ must work twice. The positive case uses $i=0$, the negative case $i=1$.
- Each pool call tests every arrow between the 36 types formed by the four atoms $\Omega,q_0,p_1,p_2$ and their ordered binary arrows and intersections. Direct search asks for the first counterexample. Tables reduce to child coverage. [The sample checks](../checks/Samples.lean) also compare the actual returned terms and the Boolean answers pointwise. The two `trio` cases use the encoded [three requests](../HP/Trio.lean) with the indicated marker and the table algorithm.

Six additional solver-only checks gave medians in microseconds of 8.07 (`tag-8`), 55.06 (`collision`), 90.55 and 94.31 (the [exchange test](../HP/SwapTest.lean) at markers 2 and 16), 2.26 (self-application at marker 16) and 678.62 ([the growing-width term](../HP/Need.lean) at parameter 3). Only the collision and self-application fail. The published suite omits the original method on these six inputs. There are no comparative times or timeout claims for them.

Load varied substantially. For example, single-call rounds on `tag-2` ranged from 2.09 to 2.44 seconds for the original test and from 13.83 to 642.79 microseconds for the solver. An exploratory run was stopped after a batch of two slow baseline calls on `tag-2`. All pilot runs are excluded. Both reported suites finished. Small differences can reflect scheduling noise. The timings give neither a complexity bound nor a guarantee of improvement.

SHA-256 for the [driver](../checks/Bench.lean) is `884e8ba06112507f7865ba3df150c7e6fb3a49764c751844dce76a2654ca19ad`. For the [raw records](bench.csv) it is `1b69f3819347cc3af80416c7b88432468ffc2bb5e233c14739b6093a41c12a70`.
