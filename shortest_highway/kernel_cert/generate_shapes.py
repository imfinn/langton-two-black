"""Pack canonical group masks in 32-bit columns, 128 groups to a page."""
from itertools import islice
from pathlib import Path
import argparse
from generate_key_catalog import binary_index

BASE = "ShortestHighway.KernelShapeData"
NS = "Highway.Census.KernelMacro.ShapeData"

def generate(source, dest):
    dest.mkdir(parents=True, exist_ok=True)
    with source.open() as data:
        modules = []
        entries = 0
        pageid = 0
        while True:
            defs, pages = [], []
            for _ in range(64):
                rows = list(islice(data, 128))
                if not rows:
                    break
                masks = []
                for row in rows:
                    k, *pixels = map(int, row.split())
                    if k != entries:
                        raise ValueError("nonconsecutive shape identifiers")
                    entries += 1
                    tile = 0
                    for pix in pixels:
                        x, y = divmod(pix, 256)
                        if not (0 <= x < 11 and 0 <= y < 32):
                            raise ValueError("cell exceeds compact tile")
                        tile |= 1 << (32 * x + y)
                    masks.append(tile)
                width = max(1,max(x.bit_length() for x in masks))
                value = sum(x << (i*width) for i,x in enumerate(masks))
                name = f"p{pageid}"
                defs.append(f"private def {name} : Nat := 0x{value:x}")
                pages.append((pageid,f"({width}, {name})"))
                pageid += 1
            if not pages:
                break
            j=len(modules);mod=f"Shapes{j:03d}";fn=f"part{j}"
            dependency=BASE+"."+modules[j-3][2] if j>=3 else "Std"
            defs.append(f"def {fn} (p : Nat) : Nat × Nat := {binary_index(pages,'p')}")
            (dest/(mod+".lean")).write_text(f"import {dependency}\n\nnamespace {NS}\n"+"\n".join(defs)+f"\nend {NS}\n")
            modules.append((pages[0][0],fn+" p",mod))
        top=[f"import {BASE}.{mod}" for _,_,mod in modules]
        top += [f"\nnamespace {NS}", "private def page (p : Nat) : Nat × Nat := "+binary_index([(p,s) for p,s,_ in modules],"p"),
                "def compact (i : Nat) : Nat :=\n  let p := page (i/128)\n  (p.2 >>> (p.1*(i%128))) % 2^p.1",f"end {NS}\n"]
        (dest/"TileLookup.lean").write_text("\n".join(top))
        print(f"{entries} shapes, {pageid} pages, {len(modules)} modules")

if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("source",type=Path)
    args.add_argument("destination",type=Path)
    ns=args.parse_args()
    generate(ns.source,ns.destination)
