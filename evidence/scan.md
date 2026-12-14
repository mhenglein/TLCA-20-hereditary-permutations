# What the two small coverage scans exercise

Neither 1,296-target scan reaches marker matching. The direct scan spends work constructing and checking trees. The table scan never calls its child solver. The [earlier slowdowns](matching.md) therefore tell us little about the cost of matching visible heads or tags.

[Quick](../HP/Quick.lean) answers this whole pool with structural tests. It had a lower median on both complete scans in both runs. It also had a **higher** median on the 76 covered targets checked through tables. These are measurements on a busy machine. The [first-counterexample equality](../HP/Quick.lean) holds for all types independently of the timings.

## Where the scans stop

As in [MatchBench](../checks/MatchBench.lean), form 36 types from four atoms $\Omega,q_0,p_1,p_2$ and their 16 ordered arrows and 16 ordered intersections. Test all $36^2$ arrows $X\to Y$. Predict the answer directly from the syntax of this pool.

| Result | Condition | Targets |
|---|---|---:|
| Covered | $Y$ is $\Omega$ or $\Omega\cap\Omega$ | 72 |
| Covered | $X=Y=B\to\Omega$ for an atom $B$ | 4 |
| Fails on identity | $Y=B\to\Omega$ and $X\ne Y$ | 140 |
| Fails on the first, widest tree | All other cases | 1,080 |

**Direct.** The [scan](../HP/Basis.lean) checks the widest sample, called the cap, first. [Its structural test](../HP/Universal.lean) leaves just the six codomains in the first three rows. The next sample has the bare variable as its body. At the identity, every required component of $Y$ must be supplied by $X$. Only the identical arrow supplies $B\to\Omega$ in this pool. Of the 76 passing types, 40 have span one and finish here. Each of the other 36 has span two, so the scan tests three more unary roots. At a unary root, the codomain either makes no demands or consumes one lambda and asks only for $\Omega$. Markers in arrow domains can be compared for equality on the variable. No lambda is checked at a marker.

This accounts for 1,296 cap checks, 216 identity checks and 108 unary checks per original direct scan. Of the 324 calls to the term tester, 140 fail at width one and require a second trial. The [driver](../checks/ScanProfile.lean) checks the cap verdicts and the predicted width-one trial results before timing. These counts follow from the visitor and the type shapes. They are separate from the wall-clock observations. [Matching.trial](../HP/Matching.lean) supplies an extra engine argument compared with [Constraint.trial](../HP/Symbolic.lean). This experiment does not isolate its cost.

**Tables.** For the 576 targets with an arrow as $Y$, [descent](../HP/Reduction.lean) inspects the arrow with an empty list of child declarations. The result of that arrow is atomic. All other codomains have no arrows. Thus the only [boxes](../HP/Boxes.lean) calls have arity zero, which tests for an empty row without using the oracle. Both baseline algorithms execute the same reduction here. In particular, the 72 trivial successes need no inspection of $X$. Quick checks supply even on these targets, giving it extra work on that subset.

Quick uses the cap test before the identity test. This order matters when both fail. The [older solver](../HP/Extend.lean) already used the identity and lambda tests but could return different witnesses. For every target in this pool that passes both checks, the codomain admits every lambda. The fallback path for harder types is outside this measurement.

## Results

Each entry is the median **microseconds per scan of the indicated group**. The columns on the right count rounds out of 12 with a lower time than the comparison method. A group retains its original target order. Each group was timed separately, so its median cannot be added to other medians to recover the complete scan.

| [Main run](scan.csv) | Constraints | Matching | Quick | Matching beats constraints | Quick beats constraints | Quick beats matching |
|---|---:|---:|---:|---:|---:|---:|
| Direct, all | 22,867.31 | 68,733.40 | 6,357.77 | 2 | 11 | 10 |
| Tables, all | 9,240.06 | 13,703.68 | 1,053.31 | 6 | 11 | 11 |
| Direct, cap failure | 14,584.60 | 14,206.46 | 3,264.96 | 5 | 11 | 11 |
| Tables, cap failure | 3,968.95 | 1,991.69 | 984.88 | 8 | 10 | 10 |
| Direct, identity failure | 4,358.68 | 5,078.93 | 200.81 | 7 | 12 | 12 |
| Tables, identity failure | 753.29 | 1,194.84 | 202.63 | 5 | 9 | 10 |
| Direct, covered | 14,005.99 | 6,339.48 | 101.21 | 10 | 12 | 12 |
| Tables, covered | 74.11 | 79.59 | 152.33 | 4 | 2 | 2 |

| [Pilot](scan-pilot.csv) | Constraints | Matching | Quick | Matching beats constraints | Quick beats constraints | Quick beats matching |
|---|---:|---:|---:|---:|---:|---:|
| Direct, all | 25,957.10 | 39,892.92 | 5,708.75 | 6 | 12 | 12 |
| Tables, all | 4,639.73 | 4,525.01 | 1,793.07 | 7 | 12 | 12 |
| Tables, covered | 196.04 | 298.25 | 478.42 | 5 | 4 | 4 |

The table medians for matching and constraints changed order between runs. Even the complete direct scan with matching ranged from 13.74 to 216.58 ms in the main run. This spread limits causal conclusions and estimates of speed ratios. The [validator](../scripts/scan_profile.py) prints all groups and the observed ranges for the complete scans.

## Reproduce

Both runs used Lean 4.33.1 in evaluator mode on a shared Apple M1 Max, arm64 macOS 26.6.2, on 14 December 2026. The pilot and main runs use identical executable definitions. Before timing, the driver checks all three optional terms and all three table verdicts pointwise against the syntax predictions. It checks the total positive count again after each timed batch.

Each scan and group has a warm-up round numbered zero followed by 12 rounds cycling through every order of the three methods twice. The driver measures elapsed nanoseconds with `IO.monoNanosNow`. For the complete pool and the cap group it runs one direct scan or four table scans per batch. The two smaller groups use four direct or 16 table scans. Input grouping, startup and printing are outside the clock.

Run from the repository root. The first command validates both recorded runs, including the warm-ups. The others produce one fresh run. The script checks sizes, counts, order, positive durations and completeness. The timings play no role in Lean's proofs.

```sh
python3 scripts/scan_profile.py
export LEAN_NUM_THREADS=1
lake build HP.Quick
mkdir -p .work/profile
nice -n 12 lake env lean -DwarningAsError=true --run checks/ScanProfile.lean > .work/profile/scan.csv
python3 scripts/scan_profile.py .work/profile/scan.csv
```
