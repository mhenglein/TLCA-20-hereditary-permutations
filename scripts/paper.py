#!/usr/bin/env python3
"""Build the standalone paper from just paper.tex. Run one bounded job."""
from zipfile import ZipFile, ZipInfo
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SCRATCH = ROOT / ".work"
ENGINE = "Tectonic 0.17.0"


def main():
    version = subprocess.check_output(["tectonic", "--version"], text=True, timeout=15).strip()
    if version != ENGINE:
        raise SystemExit(f"Expected {ENGINE}, got {version}")
    source = (ROOT / "paper.tex").read_bytes()
    SCRATCH.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="paper-", dir=SCRATCH) as name:
        folder = Path(name)
        (folder / "paper.tex").write_bytes(source)
        # Fix the PDF creation time and use the same number of passes on every build.
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000", TMPDIR=name)
        args = ["tectonic", "--untrusted", "--keep-logs", "-r", "2", "paper.tex"]
        if os.name == "posix":
            args = ["nice", "-n", "12", *args]
        subprocess.run(args, cwd=folder, env=env, check=True, timeout=180)
        log = (folder / "paper.log").read_text(errors="replace")
        issues = re.findall(r"^.*(?:Warning:|Overfull \\[hv]box|Missing character:|^!).*$", log, re.M)
        if issues:
            raise SystemExit("\n".join(issues))
        pdf = folder / "paper.pdf"
        data = pdf.read_bytes()
        if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
            raise SystemExit("Incomplete PDF")
        if (ROOT / "paper.tex").read_bytes() != source:
            raise SystemExit("Source changed during build")
        archive = folder / "paper-source.zip"
        with ZipFile(archive, "w") as package:
            package.writestr(ZipInfo("paper.tex"), source)
            package.writestr(ZipInfo("BUILD.txt"),
                "Compile paper.tex with Tectonic 0.17.0. The bibliography is included.\n"
                "From this directory on a POSIX system, run\n\n"
                "SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted --keep-logs -r 2 paper.tex\n")
        pdf.replace(ROOT / "paper.pdf")
        archive.replace(ROOT / "paper-source.zip")
        print(f"{sha256(source).hexdigest()}  paper.tex")
        print(f"{sha256(data).hexdigest()}  paper.pdf")
        print(f"{sha256((ROOT / 'paper-source.zip').read_bytes()).hexdigest()}  paper-source.zip")


if __name__ == "__main__":
    main()
