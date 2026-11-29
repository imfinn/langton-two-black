"""Regenerate Lean's untrusted finite certificates from the checked-in sources.

Run 'python3 kernel_cert/regenerate.py' inside the project. Use '--stage'
to repeat a single stage. The working directory keeps the discovered bitmaps,
row trees, and geometry ID manifest between stages. The same Lean checker
verifies every generated proposal.
"""
from pathlib import Path
import argparse
import os
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "kernel_cert"
SRC = ROOT / "ShortestHighway"
STAGES = ("discover", "export", "catalog", "geometry", "terminal", "forest", "partial")

def run(*argv):
    print("+", shlex.join(map(str,argv)), flush=True)
    subprocess.run(list(map(str, argv)), cwd=ROOT, check=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, default=ROOT/".lake/kernel-cert-hints")
    ap.add_argument("--stage", action="append", choices=STAGES,
                    help="only run specified stages, in dependency order")
    args = ap.parse_args()
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    selected = set(args.stage or STAGES)
    py = sys.executable
    compiler = shlex.split(os.environ.get("CXX","c++"))
    if "discover" in selected:
        exe=work/"discover_macro"
        run(*compiler,"-std=c++17","-O3",SCRIPTS/"discover_macro.cpp","-o",exe)
        run(exe,work)
    if "export" in selected:
        exe=work/"export_macro"
        run(*compiler,"-std=c++17","-O3",SCRIPTS/"export_macro.cpp","-o",exe)
        for rank in range(13):
            run(exe,work,rank)
    if "catalog" in selected:
        run(py,SCRIPTS/"generate_key_catalog.py",work,SRC/"KernelContactData")
        run(py,SCRIPTS/"generate_shapes.py",work/"shapes-13.tsv",SRC/"KernelShapeData")
    if "geometry" in selected:
        run(py,SCRIPTS/"make_geometry.py",work/"words-13.tsv","--out",SRC/"KernelGeometry",
            "--mapping",work/"geometry-ids.tsv")
        run(py,SCRIPTS/"make_geometry_raw.py")
    if "terminal" in selected:
        run(py,ROOT/"short_census/KernelSAT_generate.py")
        run(py,SCRIPTS/"KernelSAT_endpoints.py")
    if "forest" in selected:
        run(py,SCRIPTS/"generate_macro_forest.py",work,SRC/"KernelContactForest",work/"geometry-ids.tsv")
        run(py,SCRIPTS/"generate_row_proofs.py",work,SRC/"KernelContactProofs")
    if "partial" in selected:
        for name, limit in (("Seven", 7), ("Eight", 8)):
            run(py,SCRIPTS/"generate_partial.py",work,SRC/"KernelSATData",
                SRC/f"KernelContactPartial{name}.lean","--limit",limit)

if __name__=="__main__":
    main()
