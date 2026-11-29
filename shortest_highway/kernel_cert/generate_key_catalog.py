"""Emit random-access, kernel-readable group keys from first-admission layers.

The input files keys-0.tsv ... keys-12.tsv each contain one sorted group-ID
tuple per line, with one empty line for the blank root. IDs in outgoing edge
certificates must use the concatenation of these files in their original order.
Nothing in the soundness proof assumes the discovery program is correct.
"""
from pathlib import Path
from itertools import islice
import argparse

ROWS_PER_PAGE = 128
PAGES_PER_MODULE = 64
DIGIT_BITS = 21
STEM = "ShortestHighway.KernelContactData"
NAMESPACE = "Highway.Census.KernelContact.Data"


def binary_index(rows, variable):
    """Balanced decision tree keyed by global page number or global row index."""
    if len(rows) == 1:
        return rows[0][1]
    mid = len(rows) // 2
    lo = binary_index(rows[:mid], variable)
    hi = binary_index(rows[mid:], variable)
    return f"(if {variable} < {rows[mid][0]} then {lo} else {hi})"


def packed_key(line):
    ids = list(map(int, line.split()))
    if len(ids) > 12 or ids != sorted(ids) or any(not 0 <= i < 2**DIGIT_BITS for i in ids):
        raise ValueError(f"Unencodable key: {line.strip()}")
    code = 1
    for i in reversed(ids):
        code = (code << DIGIT_BITS) | i
    return code


def input_keys(source, limit, starts):
    count = 0
    for k in range(limit):
        starts.append((count, str(k)))
        with (source / f"keys-{k}.tsv").open() as f:
            for line in f:
                yield packed_key(line)
                count += 1
    starts.append((count, str(limit)))


def generate(source, output, limit):
    output.mkdir(parents=True, exist_ok=True)
    starts = []
    keys = input_keys(source, limit, starts)
    page_id = 0
    blocks = []
    while True:
        pages = []
        declarations = []
        for _ in range(PAGES_PER_MODULE):
            words = list(islice(keys, ROWS_PER_PAGE))
            if not words:
                break
            width = max(w.bit_length() for w in words)
            code = sum(word << (i * width) for i, word in enumerate(words))
            ident = f"p{page_id}"
            pages.append((page_id, ident))
            declarations.append(f"private def {ident} : KeyPage := ⟨{width}, 0x{code:x}⟩")
            page_id += 1
        if not pages:
            break
        block = len(blocks)
        mod = f"Keys{block:03d}"
        fn = f"block{block:03d}"
        blocks.append((pages[0][0], f"{fn} page", mod))
        declarations.append(f"def {fn} (page : Nat) : KeyPage := {binary_index(pages, 'page')}")
        dependency = STEM + "." + blocks[block-3][2] if block >= 3 else "ShortestHighway.KernelContactCatalog"
        (output / f"{mod}.lean").write_text(
            f"import {dependency}\n\nnamespace {NAMESPACE}\n\n"
            + "\n".join(declarations) + f"\n\nend {NAMESPACE}\n"
        )
    top = ["import " + STEM + "." + m for _, _, m in blocks]
    top += ["", "namespace " + NAMESPACE, "",
            "private def getPage (page : Nat) : KeyPage := " +
            binary_index([(k, v) for k, v, _ in blocks], "page"),
            "def groupsAt (i : Nat) : List Nat := (getPage (i / 128)).get (i % 128)",
            f"def firstAppearance (i : Nat) : Nat := {binary_index(starts[:-1], 'i')}",
            f"def catalog : Catalog (List Nat) := ⟨{starts[-1][0]},groupsAt,firstAppearance⟩",
            "theorem blank_member : catalog.Member 0 [] :=",
            "  catalog.member_at (i:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            "", f"end {NAMESPACE}", ""]
    (output / "Catalog.lean").write_text("\n".join(top))
    return starts, page_id


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--limit", type=int, default=13, choices=range(1, 14))
    args = parser.parse_args()
    starts, pages = generate(args.input, args.output, args.limit)
    print(f"{starts[-1][0]} indexed keys in {pages} pages")


if __name__ == "__main__":
    main()
