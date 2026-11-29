"""Rebuild the P36 census from the specified portfolio and compare the archived outputs."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

PORTFOLIO = "ea76c1709b89cb496d5cc27de3f45e361796ce96eba526e3874546fda025a48f"
STREAM = "p36/contact_stream/"
ALTERNATE = "p36/contact_black_high/"
HEADERS = (
    "algorithm array cassert climits cstdint cstdio cstdlib deque fstream "
    "iostream iterator set string unordered_map utility vector"
)


def compare(label, actual, expected):
    if actual != expected:
        raise RuntimeError(f"{label} differs from archived stdout")
    print(f"{label} matches ({len(actual):,} bytes, SHA-256 {hashlib.sha256(actual).hexdigest()})",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portfolio", type=Path)
    args = parser.parse_args()
    if hashlib.sha256(args.portfolio.read_bytes()).hexdigest() != PORTFOLIO:
        raise ValueError("The archive differs from the one used for this verification.")
    with tempfile.TemporaryDirectory(prefix="shortest-highway-") as tmp, zipfile.ZipFile(args.portfolio) as archive:
        work = Path(tmp)
        # macOS libc++ has the constituent standard headers but no GCC umbrella header.
        bits = work / "bits"
        bits.mkdir()
        (bits / "stdc++.h").write_text("".join(f"#include <{h}>\n" for h in HEADERS.split()))
        for directory, source, log in [(STREAM, "stream.cpp", "stream-13.log"),
                                       (ALTERNATE, "black_high.cpp", "black-13.log")]:
            (work / source).write_bytes(archive.read(directory + source))
            executable = work / Path(source).stem
            subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-O3", "-UNDEBUG", "-I",
                            tmp, str(work / source), "-o", str(executable)], check=True)
            output = subprocess.check_output([str(executable), "13", "stream"], cwd=tmp)
            compare(source, output, archive.read(directory + log))
            if directory == STREAM:
                (work / log).write_bytes(output)
        (work / "replay.py").write_bytes(archive.read(STREAM + "replay.py"))
        extrema = subprocess.check_output([sys.executable, "-I", "replay.py", "--ext", "stream-13.log"],
                                         cwd=tmp)
        compare("extrema replay", extrema, archive.read(STREAM + "extremal-13.log"))


if __name__ == "__main__":
    main()
