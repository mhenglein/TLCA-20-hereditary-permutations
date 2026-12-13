#!/usr/bin/env python3
"""Validate both published suites and print per-call medians in microseconds."""
import csv
import statistics
import sys
from pathlib import Path

# batch size, expected positives per call (one call can cover the whole pool)
paired = {
    "eta-p1": (200, 1), "eta-p8": (8, 1), "short-tag": (200, 1),
    "tag-200": (4, 1), "separated": (100, 1), "inner-head": (100, 0),
    "shared-yes": (100, 1), "shared-no": (10, 0), "self-app": (100, 0),
    "direct-1296": (1, 76), "tables-1296": (1, 76),
    "trio-2": (1, 1), "trio-8": (1, 1), "tag-2": (1, 1),
}
extra = {
    "tag-8": (100, 1), "collision": (100, 0), "flip-p2": (100, 1),
    "flip-p16": (100, 1), "self-p16": (100, 0), "need-3": (5, 1),
}
cases = {**paired, **extra}
columns = ["case", "round", "algorithm", "batch", "total_yes", "elapsed_ns"]


def check(path):
    expected = {}
    for name, (batch, yes) in cases.items():
        for i in range(4 if name == "tag-2" else 8):
            for alg in (["original", "constraints"] if name in paired else ["constraints"]):
                expected[name, i, alg] = batch, yes * batch
    data = {}
    with path.open(newline="") as f:
        rows = csv.reader(f)
        if next(rows, None) != columns:
            raise ValueError("Unexpected CSV header")
        for name, index, alg, size, total, duration in rows:
            i, n, elapsed = int(index), int(size), int(duration)
            if expected.pop((name, i, alg), None) != (n, int(total)) or elapsed <= 0:
                raise ValueError(f"Unexpected, duplicate or incorrect row {rows.line_num}")
            if i:  # exclude warm-up
                data.setdefault((name, alg), []).append(elapsed / (1000 * n))
    if expected:
        raise ValueError(f"Missing {len(expected)} records, including {next(iter(expected))}")
    print(f"{'case':14} {'rounds':>6} {'original (us)':>15} {'constraints (us)':>17}")
    for name in cases:
        new = data[name, "constraints"]
        old = f"{statistics.median(data[name, 'original']):.2f}" if name in paired else "-"
        print(f"{name:14} {len(new):6} {old:>15} {statistics.median(new):17.2f}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 scripts/bench.py [combined.csv]")
    check(Path(sys.argv[1]) if len(sys.argv) == 2
          else Path(__file__).resolve().parents[1] / "evidence" / "bench.csv")
