#!/usr/bin/env python3
"""Check the paired matching experiment. Print median microseconds per call."""
import csv
from pathlib import Path
import statistics
import sys

# Expected batch size and positive answers per invocation.
cases = {
    "eta-p1": (100, 1), "eta-p8": (100, 1), "double-p1": (30, 1),
    "double-w2": (4, 0), "closed-2": (30, 1), "closed-3": (30, 1),
    "closed-4": (8, 1), "old-free": (100, 1), "shared-yes": (100, 1),
    "shared-no": (100, 0), "fallback": (100, 1), "mixed": (40, 1),
    "late": (100, 1), "symbolic": (60, 1), "symbolic-no": (30, 0),
    "self-app": (100, 0), "unmarked": (200, 1), "flip-p16": (100, 1),
    "reverse-3": (20, 1), "reverse-4": (5, 1), "reverse-5": (1, 1),
    "reverse-6": (1, 1), "missing-6": (1, 0), "nested-4": (4, 1),
    "overlap-4": (4, 0), "need-3": (5, 1), "direct-1296": (1, 76),
    "tables-1296": (1, 76), "trio-2": (1, 1), "trio-8": (1, 1),
}
columns = ["case", "round", "algorithm", "batch", "total_yes", "elapsed_ns"]


def check(path):
    expected = []
    for name, (size, yes) in cases.items():
        for i in range(8):
            order = ("constraints", "matching")
            for algorithm in (order[::-1] if i % 2 else order):
                expected.append([name, str(i), algorithm, str(size), str(size * yes)])
    data = {}
    with path.open(newline="") as f:
        rows = csv.reader(f)
        if next(rows, None) != columns:
            raise ValueError("Unexpected CSV header")
        for key in expected:
            row = next(rows, [])
            if len(row) != 6 or row[:-1] != key or int(row[-1]) <= 0:
                raise ValueError(f"Expected {key} and positive time at line {rows.line_num}")
            label, index, method, batch, _ = key
            if index != "0":
                data.setdefault((label, method), []).append(int(row[-1]) / (1000 * int(batch)))
        if next(rows, None) is not None:
            raise ValueError("Extra data")
    print("case            constraints_us     matching_us     faster_rounds")
    for name in cases:
        old, new = data[name, "constraints"], data[name, "matching"]
        wins = sum(b < a for a, b in zip(old, new))
        print(f"{name:14} {statistics.median(old):15.2f} {statistics.median(new):15.2f} {wins:12}")


def control(path):
    with path.open(newline="") as f:
        rows = csv.reader(f)
        if next(rows, None) != columns:
            raise ValueError("Unexpected control header")
        samples = []
        for i in range(8):
            row = next(rows, [])
            if (len(row) != 6 or row[:5] != ["double-p2", str(i), "matching", "1", "0"]
                    or int(row[-1]) <= 0):
                raise ValueError(f"Invalid control row {rows.line_num}")
            if i:
                samples.append(int(row[-1]) / 1000)
        if next(rows, None) is not None:
            raise ValueError("Extra control data")
    print(f"double-p2      {'n/a':>15} {statistics.median(samples):15.2f} {'n/a':>12}")


if __name__ == "__main__":
    default = Path(__file__).resolve().parents[1] / "evidence" / "matching.csv"
    if len(sys.argv) == 1:
        check(default)
        control(default.with_name("repeated.csv"))
    elif len(sys.argv) in (2, 3):
        check(Path(sys.argv[1]))
        if len(sys.argv) == 3:
            control(Path(sys.argv[2]))
    else:
        raise SystemExit("usage: matching.py [paired.csv [control.csv]]")
