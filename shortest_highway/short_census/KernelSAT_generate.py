"""Generate a searchable, kernel-checked index of terminal word witnesses."""
from pathlib import Path
HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "ShortestHighway" / "KernelSATData"
CHUNK = 512
LEAF = 16
# The certification library verifies this read word and its cyclic shifts.
STANDARD = 0x30d86b698679a17842f090f42c

def words():
    value = 0
    for line in (HERE / "prefix-cache.hex").read_text().splitlines():
        value += int(line,16)
        yield value

def witnesses(word):
    x = y = heading = 0
    xs = []
    ys = []
    headings = []
    for i in range(105):
        xs.append(x)
        ys.append(y)
        headings.append(heading)
        heading = (heading + (-1 if word >> i & 1 else 1)) % 4
        x += (0, 1, 0, -1)[heading]
        y += (1, 0, -1, 0)[heading]
    packed = hints = 0
    needpath = False
    for p in range(2, 105, 2):
        if (word ^ (word >> p)) & ((1 << (104 - p)) - 1):
            continue
        dx, dy = xs[p], ys[p]
        size = max(abs(dx), abs(dy))
        if headings[p] or size < 2 or 26 * size > p:
            continue
        for i in range(p):
            n = 0
            for j in range(p):
                ax, ay = xs[j] - xs[i], ys[j] - ys[i]
                if ax == ay == 0:
                    n += j < i
                else:
                    a, d = (ax, dx) if dx else (ay, dy)
                    shift, rem = divmod(a,d)
                    n += not rem and shift > 0 and ax == shift * dx and ay == shift * dy
            if n % 2 != ((word >> i) & 1):
                witness = i
                needpath = True
                break
        else:
            if p != 104:
                raise ValueError(f"Unexpected shorter word at {p}")
            k = next(j for j in range(104)
                     if ((word | (word << 104)) >> j) % (1 << 104) == STANDARD)
            witness = 104 + k
        hints |= witness << (8*(p//2-1))
    if needpath:
        for i, (x,y,h) in enumerate(zip(xs,ys,headings)):
            if not (-64 <= x < 64 and -64 <= y < 64):
                raise ValueError("Coordinate outside path packing range")
            packed |= ((x+64)*512 + (y+64)*4 + h) << (16*i)
    return f"⟨0x{word:x}, 0x{hints:x}, 0x{packed:x}⟩"

def combine(nodes, name, lines, public=False):
    # The same split is used by the term and its proof. The safe-index lemma
    # does not require a trusted sortedness or completeness promise.
    while len(nodes) > 1:
        next_nodes=[]
        for i in range(0,len(nodes),2):
            if i+1 == len(nodes):
                next_nodes.append(nodes[i])
                continue
            a,lo = nodes[i]
            b,hi = nodes[i+1]
            n = f"{name}_{len(nodes)}_{i}"
            lines += [f"private def {n} : Index := .fork 0x{hi:x} {a} {b}",
                      f"private theorem {n}_safe : Safe {n} := forkSafe {a}_safe {b}_safe"]
            next_nodes.append((n,lo))
        nodes=next_nodes
    node,lo=nodes[0]
    public_prefix="" if public else "private "
    lines += [f"{public_prefix}def {name} := {node}",
              f"{public_prefix}theorem {name}_safe : Safe {name} := {node}_safe"]
    return name,lo

def build_chunk(i,data,chain):
    idx = f"kernelBlock{i:03}"
    name=f"Block{i:03}"
    dep = "ShortestHighway.KernelSAT" if i < chain else f"ShortestHighway.KernelSATData.Block{i-chain:03}"
    lines = [f"import {dep}", "", "namespace Highway.KernelCensus", "set_option Elab.async false",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
    nodes=[]
    for j in range(0,len(data),LEAF):
        k = f"g{i:03}_{j//LEAF:02}"
        rows=data[j:j+LEAF]
        r = k+"_rows"
        lines += [f"private def {r} : List Entry := [",",\n".join("  "+witnesses(w) for w in rows)+"]",
                  f"private def {k} : Index := .leaf ({r}.map Entry.word)",
                  f"private theorem {k}_safe : Safe {k} := leafSafe (es := {r}) (by decide +kernel)",""]
        nodes.append((k,rows[0]))
    pair=combine(nodes,idx,lines,True)
    lines+=["","end Highway.KernelCensus",""]
    (OUT/(name+".lean")).write_text("\n".join(lines))
    return pair

if __name__=="__main__":
    OUT.mkdir(exist_ok=True)
    ws=list(words())
    if len(ws) != 205594 or any(a >= b for a, b in zip(ws, ws[1:])):
        raise ValueError("Expected the original 205,594 distinct terminal words in ascending order")
    chain=4
    nodes=[build_chunk(i,ws[j:j+CHUNK],chain) for i,j in enumerate(range(0,len(ws),CHUNK))]
    imports=[f"import ShortestHighway.KernelSATData.Block{i:03}" for i in range(max(0,len(nodes)-chain),len(nodes))]
    lines=[*imports,"","namespace Highway.KernelCensus",""]
    combine(nodes,"terminalIndex",lines,True)
    lines+=["","end Highway.KernelCensus",""]
    (OUT.parent/"KernelSATLookup.lean").write_text("\n".join(lines))
