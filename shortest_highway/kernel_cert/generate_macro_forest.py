"""Translate KMC1 macro row hints into paged, kernel-readable Lean values.

The input directory contains keys-0.tsv through keys-12.tsv and cert-K.bin
per rank. Keys use concatenated file order. A KMC1 node is preorder
<IIhBH> (word, successor or 0xffffffff, shift, added slot or 255, child count);
each child begins with <Bh> (slot, dy). A page shares identical subtrees.
No proved declaration is emitted by this data converter.
"""
import argparse
import mmap
import struct
from pathlib import Path

from generate_key_catalog import binary_index

HEADER = struct.Struct("<IIhBH")
EDGE = struct.Struct("<Bh")
ROWS_PER_FILE = 512
NUMBERS_PER_PAGE = 64
STEM = "ShortestHighway.KernelContactForest"
NAMESPACE = "Highway.Census.KernelMacro.Forest"


def zigzag(i):
    return 2*i if i >= 0 else -2*i-1


class TreePage:
    def __init__(self, geometry_ids):
        self.geometry_ids = geometry_ids
        self.roots = []
        self.nodes = []
        self.edges = []
        self.interned = {}

    def read_tree(self, data, pos, depth):
        if depth > 12:
            raise ValueError(f"More than twelve contacts at byte {pos}")
        word, nxt, shift, added, size = HEADER.unpack_from(data, pos)
        pos += HEADER.size
        word = self.geometry_ids[word]
        nxt = 0 if nxt == 0xffffffff else nxt+1
        added = 0 if added == 255 else added+1
        if word >= 2**21 or nxt >= 2**22 or added >= 16:
            raise ValueError("Macro scalar exceeds its slot")
        signature = word + (nxt << 21) + (zigzag(shift) << 43) + (added << 59)
        children = []
        for _ in range(size):
            slot, dy = EDGE.unpack_from(data, pos)
            if slot >= 16:
                raise ValueError("Child slot exceeds its field")
            child, pos = self.read_tree(data, pos+EDGE.size, depth+1)
            children.append(slot + (zigzag(dy) << 4) + (child << 20))
        key = (signature, tuple(children))
        index = self.interned.get(key)
        if index is None:
            index = len(self.nodes)
            self.interned[key] = index
            self.nodes.append(signature + (size << 63) + (len(self.edges) << 79))
            self.edges.extend(children)
        return index, pos

    def source(self, name, parent):
        lines = ["import "+parent, "", "namespace "+NAMESPACE, ""]
        for field in ("roots", "nodes", "edges"):
            values = getattr(self, field) or [0]
            width = max(1, max(values).bit_length())
            blocks = []
            for lo in range(0, len(values), NUMBERS_PER_PAGE):
                i = lo // NUMBERS_PER_PAGE
                packed = sum(w << (width*j) for j, w in enumerate(values[lo:lo+NUMBERS_PER_PAGE]))
                const = f"{name}_{field}_{i}"
                lines.append(f"private def {const} : Nat := 0x{packed:x}")
                blocks.append((i, const))
            lines.extend([f"private def {name}_{field}_get (i : Nat) : Nat :=", "  "+binary_index(blocks, "i")])
            lines.append(f"private def {name}_{field} : NumberTable := ⟨{width},{name}_{field}_get⟩")
        lines += [f"def {name} : MacroPage := ⟨{name}_roots,{name}_nodes,{name}_edges⟩",
                  "", "end "+NAMESPACE, ""]
        return "\n".join(lines)


def counts_and_modules(source, limit):
    counts = []
    modules = []
    for rank in range(limit):
        with (source / f"keys-{rank}.tsv").open('rb') as f:
            count = sum(1 for _ in f)
        counts.append(count)
        modules.extend((rank, i, f"R{rank:02}P{i:04d}")
                       for i in range((count+ROWS_PER_FILE-1)//ROWS_PER_FILE))
    return counts, modules


def geometry_map(source, atlas):
    # The producer sorts the full (length, chronological word) pairs before
    # assigning its KMC1 ordinals. The geometrical library has its own IDs.
    words = []
    with (source / "words-13.tsv").open() as f:
        for row in f:
            length, upper, lower = row.split()
            words.append((int(length), (int(upper,16)<<64)+int(lower,16)))
    words.sort()
    ids = {}
    with atlas.open() as f:
        for row in f:
            length, w, idx = row.split()
            ids[(int(length),int(w,16))] = int(idx)
    if set(words) != set(ids) or len(words) != len(ids):
        raise ValueError("Word and geometry manifest mismatch")
    return [ids[w] for w in words]


def generate(source, output, limit, atlas):
    output.mkdir(parents=True, exist_ok=True)
    ids = geometry_map(source, atlas)
    counts, modules = counts_and_modules(source, limit)
    chunk_number = 0
    start = 0
    allnodes = alledges = 0
    sections = []
    for rank in range(limit):
        count = counts[rank]
        with (source / f"cert-{rank}.bin").open('rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
            if data[:4] != b'KMC1':
                raise ValueError(f"Invalid certificate header at rank {rank}")
            pos = 4
            for local in range(0, count, ROWS_PER_FILE):
                rank_, part, module = modules[chunk_number]
                assert rank_ == rank and part == local//ROWS_PER_FILE
                page = TreePage(ids)
                for _ in range(min(count-local, ROWS_PER_FILE)):
                    root, pos = page.read_tree(data, pos, 0)
                    page.roots.append(root)
                # Three dependency chains bound peak memory during a clean checkout.
                parent = STEM+"."+modules[chunk_number-3][2] if chunk_number>=3 else "ShortestHighway.KernelMacroNode"
                tag = f"r{rank:02}p{part:04d}"
                (output / f"{module}.lean").write_text(page.source(tag,parent))
                sections.append((start+local, f"{tag}.tree (i-{start+local})", module))
                allnodes += len(page.nodes)
                alledges += len(page.edges)
                chunk_number += 1
            if pos != len(data):
                raise ValueError(f"Rank {rank} has trailing bytes (row count or schema mismatch)")
        start += count
    imports = ["import "+STEM+"."+m for _, _, m in sections[-3:]]
    # Select a block of up to 64 page intervals before descending to a page.
    lines = imports + ["", "namespace "+NAMESPACE, ""]
    tops = []
    for block in range(0,len(sections),64):
        entries = sections[block:block+64]
        tag = f"trees{block//64:03}"
        lines.extend([f"private def {tag} (i : Nat) : MacroNode :=",
                      "  "+binary_index([(lo,v) for lo,v,_ in entries],"i")])
        tops.append((entries[0][0], f"{tag} i"))
    lines.extend(["def tree (i : Nat) : MacroNode :=", "  "+binary_index(tops,"i"),
                  "", "end "+NAMESPACE, ""])
    (output/"Forest.lean").write_text("\n".join(lines))
    print(f"{start} roots in {chunk_number} Lean modules; {allnodes} stored nodes, {alledges} stored edges")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("input", type=Path)
    arg.add_argument("output", type=Path)
    arg.add_argument("atlas", type=Path, help="geometry-ids.tsv from the kernel geometry table")
    arg.add_argument("--limit", type=int, default=13, choices=range(1,14))
    a=arg.parse_args()
    generate(a.input,a.output,a.limit,a.atlas)


if __name__=="__main__":
    main()
