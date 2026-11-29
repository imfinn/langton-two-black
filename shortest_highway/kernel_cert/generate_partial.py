"""Produce a self-contained kernel certificate for an initial set of admission ranks.

Sources are the KMC1 preorder forest and its indexed shape/word catalogs. The generated
Lean file checks each path directly and imports only general soundness lemmas. Terminal
witnesses can be obtained from the generated word-certificate source directory.
"""
from pathlib import Path
import argparse
import re
from generate_key_catalog import binary_index
from generate_macro_forest import TreePage
from generate_row_proofs import join

def entry(n, w):
    x = y = 0
    heading = 1
    seen = black = flips = 0
    for t in range(n):
        bit = (w >> t) & 1
        assert x >= 0
        address = 1 << (256*x + y + 128)
        if seen & address:
            assert bool(bit) == bool((black ^ flips) & address)
        elif bit:
            black |= address
        seen |= address
        flips ^= address
        heading = (heading + (-1 if bit else 1)) % 4
        x += (0,1,0,-1)[heading]
        y += (1,0,-1,0)[heading]
    dir_name = ("north","east","south","west")[heading]
    frame = f"⟨({x},{y}),.{dir_name},0x{seen:x},0x{black:x},0x{flips:x}⟩"
    return f"⟨(0,0),.east,{n},0x{w:x},{frame}⟩", n == 104 and x >= 0

def groups(xs):
    return "[" + ",".join(map(str,xs)) + "]"

def lookup(lines, name, typ, pairs):
    # Avoid large nested source terms in a single definition.
    cut = 32
    blocks = []
    for j in range(0,len(pairs),cut):
        ident = name + str(j//cut)
        lines.append(f"private def {ident} (i : Nat) : {typ} := {binary_index(pairs[j:j+cut],'i')}")
        blocks.append((pairs[j][0],ident+" i"))
    lines.append(f"private def {name} (i : Nat) : {typ} := {binary_index(blocks,'i')}")

def batches(lines, name, pred, test, sound, lo, length, batch_size):
    parts=[]
    for j in range(0,length,batch_size):
        part=name+str(j//batch_size)
        size=min(length-j,batch_size)
        parts.append(part)
        lines.extend([f"private theorem {part} : Range ({pred}) {lo+j} {size} :=",
                      f"  range_of_check (test:={test}) ({sound}) (by decide +kernel)"])
    lines.extend([f"private theorem {name} : Range ({pred}) {lo} {length} :=", "  "+join(parts)])

def generate(inp, sat_dir, out, k):
    raw_words = []
    for line in (inp/'words-13.tsv').read_text().splitlines():
        n,a,b = line.split()
        raw_words.append((int(n),(int(a,16)<<64)+int(b,16)))
    raw_words.sort()
    catalog_keys = []
    starts = []
    for r in range(k+1):
        starts.append(len(catalog_keys))
        catalog_keys.extend(tuple(map(int,s.split()))
                            for s in (inp/f'keys-{r}.tsv').read_text().splitlines())
    used_tiles = {t for key in catalog_keys for t in key}
    tiles = {}
    for s in (inp/'shapes-13.tsv').open():
        row = list(map(int,s.split()))
        if row[0] in used_tiles:
            tiles[row[0]]=sum(1<<(32*(c//256)+c%256) for c in row[1:])
    originals = TreePage(range(len(raw_words)))
    data = [(inp/f'cert-{r}.bin').read_bytes() for r in range(k)]
    def populate(page):
        for r,buf in enumerate(data):
            assert buf[:4]==b'KMC1'
            offset=4
            for _ in range(starts[r+1]-starts[r]):
                i,offset=page.read_tree(buf,offset,0)
                page.roots.append(i)
            assert offset==len(buf)
    populate(originals)
    needed = sorted({n%(1<<21) for n in originals.nodes})
    frames = {i:entry(*raw_words[i]) for i in needed}
    words = sorted(needed,key=lambda i:frames[i][1])
    first_term = sum(not frames[i][1] for i in words)
    ids = {w:i for i,w in enumerate(words)}
    page = TreePage(ids)
    populate(page)
    namespace = f"Highway.Census.KernelContact.Partial{k}"
    page_src = page.source("trees","ShortestHighway.KernelContactPartial").replace(
        "import ShortestHighway.KernelContactPartial",
        "import ShortestHighway.KernelContactPartial\nimport ShortestHighway.KernelSAT").replace(
        "Highway.Census.KernelMacro.Forest",namespace)
    # Open the namespaces before the generated page definitions.
    page_src = page_src.replace("namespace "+namespace,"namespace "+namespace+"\nopen Highway.Census.KernelMacro",1)
    lines=["namespace "+namespace, "open Highway.Census.KernelMacro", "set_option maxRecDepth 20000",
           "set_option maxHeartbeats 0","set_option Elab.async false","set_option linter.unusedVariables false"]
    for i,key in enumerate(words):
        lines.append(f"private def e{i} : Entry := "+frames[key][0])
    lookup(lines,"entries","Entry",[(i,f"e{i}") for i in range(len(words))])
    lookup(lines,"tileBits","Nat",[(i,hex(b)) for i,b in sorted(tiles.items())])
    lookup(lines,"keys","List Nat",[(i,groups(key)) for i,key in enumerate(catalog_keys)])
    levels=list(zip(starts[:k],map(str,range(k))))
    lines.append(f"private def rank (i:Nat) := if i < {starts[k]} then {binary_index(levels,'i')} else {k}")
    lines.append(f"private def cat : Catalog (List Nat) := ⟨{len(catalog_keys)},keys,rank⟩")
    lines.append(f"private def s : Forest := ⟨tileBits,cat,entries,{len(words)},fun i => decide ({first_term}≤i ∧ i<{len(words)})⟩")
    hints={}
    term_words = {raw_words[key][1] for key in words[first_term:]}
    for src in sorted(sat_dir.glob("Block*.lean")):
        for a,b,c in re.findall(r'⟨(0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)⟩',src.read_text()):
            w=int(a,16)
            if w in term_words:
                hints[w]=b,c
    assert set(hints)==term_words
    lookup(lines,"hint","Nat × Nat",[(i,"("+",".join(hints[raw_words[key][1]])+")")
           for i,key in enumerate(words) if i>=first_term])
    lines.append("private def sat (i : Nat) : Highway.KernelCensus.Entry := ⟨(entries i).word,(hint i).1,(hint i).2⟩")
    batches(lines,"geometry","fun i => (entries i).Valid","fun i => atomic (entries i)",
            "fun _ h => atomic_sound h",0,len(words),4)
    batches(lines,"terminals","fun i => goodPrefix (entries i).word=true",
            "fun i => Highway.KernelCensus.checkEntry (sat i)",
            "fun _ h => Highway.KernelCensus.good_of_entry h",first_term,len(words)-first_term,12)
    lines.extend(["private def runRow (i : Nat) := checkTree s (s.catalog.rank i+1) 13 (trees.tree i) 0 (s.catalog.key i) []",
        "private def Verified (i : Nat) := ∃ t, checkTree s (s.catalog.rank i+1) 13 t 0 (s.catalog.key i) [] = true"])
    batches(lines,"rows","Verified","runRow","fun i h => ⟨trees.tree i,h⟩",0,starts[k],8)
    lines.extend([f"theorem checked : CoverageTo {k} := by",
        "  apply forest_coverage (s:=s) (by decide) (Catalog.member_at (i:=0) (by decide +kernel) (by decide +kernel) rfl)",
        "    (fun i hi => range_complete geometry i hi) ?_ ?_",
        "  · intro i hi","    obtain ⟨lo,high⟩ := of_decide_eq_true hi",
        f"    exact Bool.or_eq_true_iff.mpr (.inr (terminals i lo (by omega)))",
        "  · intro i hi hr", f"    have b : i < {starts[k]} := by",
        f"      by_cases h : i < {starts[k]}","      · exact h","      · simp [s,cat,rank,h] at hr",
        "    exact range_complete rows i b","",
        f"theorem finite_translating_period {{state onset P drift}} (fs : FinitePaint state) (tr : Translates state onset P drift) : {8*k+4} ≤ P :=",
        f"  period_of_coverage (K:={k}) (by decide) checked fs tr",
        "#print axioms finite_translating_period","end "+namespace,""])
    out.write_text(page_src+"\n"+"\n".join(lines))
    print(k,starts[k],"roots",len(words),"words",len(term_words),"terminals",out,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("sat_dir",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--limit",type=int,choices=range(2,13),default=7)
    args=p.parse_args()
    generate(args.input,args.sat_dir,args.output,args.limit)
