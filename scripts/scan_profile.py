#!/usr/bin/env python3
"""Validate the three-way small-scan profile and report times per scan in µs."""
import csv
from pathlib import Path
from statistics import median
import sys


HEADER = "scan,group,targets,round,algorithm,batch,total_yes,elapsed_ns".split(",")
GROUPS = {"all": (1296, 76), "cap": (1080, 0), "identity": (140, 0), "covered": (76, 76)}
METHODS = {"c": "constraints", "m": "matching", "q": "quick"}
ORDERS = ("cmq", "qmc", "mqc", "cqm", "qcm", "mcq")


def read_profile(path):
    samples = {}
    with path.open(newline="") as f:
        rows = csv.reader(f)
        if next(rows, None) != HEADER:
            raise ValueError("Unexpected header")
        for group, (size, yes) in GROUPS.items():
            for scan in ("direct", "tables"):
                batch = (4 if scan == "tables" else 1) * (4 if size < 200 else 1)
                data = samples[scan, group] = {key: [] for key in METHODS}
                for i in range(13):
                    for key in ORDERS[i % 6]:
                        expected = [scan, group, str(size), str(i), METHODS[key],
                                    str(batch), str(batch * yes)]
                        row = next(rows, [])
                        if (row[:-1] != expected or not row[-1].isdecimal()
                                or int(row[-1]) <= 0):
                            raise ValueError(f"Expected {expected} and positive ns at row {rows.line_num}")
                        if i:
                            data[key].append(int(row[-1]) / (1000 * batch))
        if next(rows, None) is not None:
            raise ValueError("Extra records")
    return samples


def wins(test, base):
    return sum(x < y for x, y in zip(test, base))


def report(samples):
    print("scan   group     constraints    matching       quick    M<C  Q<C  Q<M")
    for (scan, group), data in samples.items():
        c, m, q = (data[key] for key in "cmq")
        print(f"{scan:6} {group:9} {median(c):11.2f} {median(m):11.2f} {median(q):11.2f}"
              f" {wins(m, c):6} {wins(q, c):4} {wins(q, m):4}")
    for scan in ("direct", "tables"):
        for key, name in METHODS.items():
            times = samples[scan, "all"][key]
            print(f"{scan:6} {name:11} min {min(times):.2f} max {max(times):.2f}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: scan_profile.py [scan.csv]")
    default = Path(__file__).resolve().parents[1] / "evidence" / "scan.csv"
    paths = [Path(sys.argv[1])] if len(sys.argv) == 2 else [default, default.with_name("scan-pilot.csv")]
    for path in paths:
        print(path.name)
        report(read_profile(path))
