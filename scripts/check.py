#!/usr/bin/env python3
"""Rebuild and audit the entire standalone Lean development in a fresh local directory."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SCRATCH = ROOT / ".work"
VERSION = "4.33.1"
REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|opaque|unsafe|partial|native_decide|implemented_by|extern|elab_rules|macro_rules|set_option|run_tac|run_cmd)\b")
ENV = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
    ENV.pop(key, None)
ENV.setdefault("LEAN_NUM_THREADS", "3")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(work, *args):
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=work, env=ENV, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode or re.search(r"(?:warning|error):", result.stdout, re.I):
        raise SystemExit(result.stdout or f"Command failed ({result.returncode})")
    return result.stdout


def hashes(paths):
    return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}


def check(work):
    sources = sorted([ROOT / "HP.lean", *(ROOT / "HP").rglob("*.lean")])
    files = sources + [ROOT / f for f in ("lakefile.toml", "lean-toolchain", "lake-manifest.json",
                                           "checks/Audit.lean", "checks/axioms.txt", "scripts/check.py")]
    digest = hashes(files)
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, ".") for p in sources}
    for p in sources:
        src = p.read_text()
        require(not FORBIDDEN.search(src), f"Unexpected proof source token in {p.name}")
        for dep in re.findall(r"^import (\S+)", src, re.M):
            require(dep == "Init" or dep in modules, f"Unexpected import {dep}")
    for p in files:
        out = work / p.relative_to(ROOT)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, out)
        require(sha256(out.read_bytes()).hexdigest() == digest[str(p.relative_to(ROOT))],
                "Inputs changed during staging")
    pin = (work / "lean-toolchain").read_text().strip()
    require(pin == "leanprover/lean4:v" + VERSION, "Unexpected toolchain pin")
    require(json.loads((work / "lake-manifest.json").read_text())["packages"] == [],
            "Unexpected packages")
    version = run(work, "lake", "env", "lean", "--version")
    require(f"version {VERSION}," in version and f"commit {REV}" in version, version)
    run(work, "lake", "build")
    print("Clean build passed", flush=True)
    actual = run(work, "lake", "env", "lean", "-DwarningAsError=true", "checks/Audit.lean")
    wanted = (work / "checks/axioms.txt").read_text().splitlines()
    asked = re.findall(r"^#print axioms (\S+)", (work / "checks/Audit.lean").read_text(), re.M)
    report = [s for s in actual.splitlines() if s.startswith("'HP.")]
    require([s.split("'")[1] for s in report] == asked and len(asked) == len(set(asked)) > 0,
            "Incomplete or duplicated theorem report")
    require(report == wanted, "Exact dependency list changed\n" + actual)
    counts = {name: int(n) for name, n in re.findall(r"^checked (\S+) (\d+)$", actual, re.M)}
    require(set(counts) == modules, f"Module coverage mismatch {set(counts) ^ modules}")
    require(all(counts[m] > 0 for m in modules if m != "HP"), "Empty proof module")
    print(f"Audited {sum(counts.values())} declarations, {len(report)} exact axiom sets", flush=True)
    replay = run(work, "lake", "env", "leanchecker", "--verbose", "HP")
    names = re.findall(r"^replaying (\S+)$", replay, re.M)
    require(set(names) == modules and len(names) == len(modules), replay)
    fresh = run(work, "lake", "env", "leanchecker", "--fresh", "--verbose", "HP")
    require("replaying HP with --fresh" in fresh.splitlines(), fresh)
    require(hashes(files) == digest, "Inputs changed during verification")
    receipt = {
        "result": "PASS", "lean": pin, "revision": REV, "external_packages": [],
        "fresh_copy": True, "kernel_replay": sorted(names),
        "fresh_kernel_including_imports": "HP", "module_declarations": counts,
        "total_declarations": sum(counts.values()), "exact_axiom_sets": len(report),
        "axioms": "checks/axioms.txt", "sha256": digest
    }
    result = work / "verification.json"
    result.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    (ROOT / "evidence").mkdir(exist_ok=True)
    result.replace(ROOT / "evidence/verification.json")
    print(f"PASS. Replayed all {len(names)} modules and the imported closure from an empty environment.")


if __name__ == "__main__":
    SCRATCH.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="replay-", dir=SCRATCH) as directory:
        check(Path(directory))
