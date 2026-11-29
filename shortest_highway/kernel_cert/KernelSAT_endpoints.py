"""Certify the terminal word column of the generated geometry atlas."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "ShortestHighway"
GEOM = SRC / "KernelGeometry"
DATA = SRC / "KernelSATEndData"
BRIDGE = SRC / "KernelSATEndBridge"
FIRST = 908452
LAST = 1114046
OFFSET = 727033
BLOCK = 512
PREFIX = "ShortestHighway."
CHAIN = 3
WORD_ROW = re.compile(r'private def (p4_\d+)d : AtlasPage := ⟨\d+,(\d+),[^,]+,([^,]+),')
SHAPE = re.compile(r'def (p4_\d+) : Atlas := \.page \w+ (\d+)')
JOIN = re.compile(r'def (\w+) : Atlas := \.join (\d+) (\w+) (\w+)')
HEAD = ["", "namespace Highway.KernelCensus", "open Census.KernelMacro Census.KernelMacro.RawGeometry",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 150000", "set_option Elab.async false", ""]
END = ["", "end Highway.KernelCensus", ""]

def write(path, imports, body, geom=True):
    head = HEAD if geom else [line.replace(" Census.KernelMacro.RawGeometry", "") for line in HEAD]
    text = "\n".join([*["import " + PREFIX + x for x in sorted(set(imports))], *head, *body, *END])
    if not path.exists() or path.read_text() != text:
        path.write_text(text)

def main():
    DATA.mkdir(exist_ok=True)
    BRIDGE.mkdir(exist_ok=True)
    ws=[]
    last=0
    for line in (ROOT/"short_census/prefix-cache.hex").read_text().splitlines():
        last += int(line,16); ws.append(last)
    assert len(ws)==LAST-FIRST
    extent = {"level3": (0, OFFSET)}
    work = []
    base=OFFSET
    for mi, src in enumerate(sorted(GEOM.glob("L4M*.lean"))):
        name=src.stem
        text=src.read_text()
        lens={n:int(k) for n,k in SHAPE.findall(text)}
        data_body=[]
        link_body=[]
        imports=["KernelSATEndBase"]
        for pn,bits,packed in WORD_ROW.findall(text):
            n=lens[pn]; width=int(bits)
            off=base
            extent[pn]=(off,n);base+=n
            pr="safe_"+pn
            if base <= FIRST:
                link_body.append(f"theorem {pr} : GeometrySafe {pn} {off} := belowSafe (by decide +kernel)")
                continue
            left=(max(FIRST,off)-FIRST)//BLOCK
            right=(base-1-FIRST)//BLOCK
            assert left <= right <= left+1
            for b in range(left,right+1):
                imports.append(f"KernelSATData.Block{b:03}")
            ix=f"kernelBlock{left:03}"
            safe=ix+"_safe"
            if right != left:
                pivot=hex(ws[right*BLOCK])
                ix=f"(Index.fork {pivot} {ix} kernelBlock{right:03})"
                safe=f"(forkSafe (k := {pivot}) {safe} kernelBlock{right:03}_safe)"
            pv=int(packed,0)
            for j in range(n):
                if off+j>=FIRST:
                    assert (pv>>(width*j))% (1<<width)==ws[off+j-FIRST]
            # Only the packed word field is needed. Other geometric fields are
            # validated by the atlas's separate trace proof.
            data_body.extend([f"def w_{pn} : Nat := {packed}",
               f"theorem w_{pn}_good : WordPageGood {off} {n} {width} w_{pn} :=",
               f"  certifyWordPage (ix := {ix}) {safe} (by decide +kernel)", ""])
            link_body.append(f"theorem {pr} : GeometrySafe {pn} {off} := by apply pageSafe; exact w_{pn}_good")
        for nm,k,l,r in JOIN.findall(text):
            lo,len_l=extent[l]; other,len_r=extent[r]
            assert lo+len_l==other and len_l==int(k)
            extent[nm]=lo,len_l+len_r
            link_body.append(f"theorem safe_{nm} : GeometrySafe {nm} {lo} := joinSafe safe_{l} safe_{r}")
        if data_body:
            p=len(work)
            if p>=CHAIN: imports.append("KernelSATEndData."+work[-CHAIN])
            write(DATA/(name+".lean"),imports,data_body,False)
            links=["KernelSATEndData."+name,f"KernelGeometryRaw.R4_{mi//16:03}"]
            if p>=CHAIN: links.append("KernelSATEndBridge."+work[-CHAIN])
            write(BRIDGE/(name+".lean"),links,link_body)
            work.append(name)
    assert base==LAST
    body=[]
    for nm,k,l,r in JOIN.findall((GEOM/"Level4.lean").read_text()):
        lo,ls=extent[l]; rlo,rs=extent[r]
        assert rlo==lo+ls and ls==int(k)
        extent[nm]=lo,ls+rs
        if rlo+rs<=FIRST: continue
        if rlo<=FIRST:
            body.append(f"private theorem left_{nm} : GeometrySafe {l} {lo} := belowSafe (by decide +kernel)")
            sleft=f"left_{nm}"
        else:sleft=f"safe_{l}"
        body.append(f"theorem safe_{nm} : GeometrySafe {nm} {lo} := joinSafe {sleft} safe_{r}")
    body+=["", "/-- The terminal word IDs are one checked half-open interval in the atlas. -/",
           "theorem atlas_terminal_safe (i : Nat) (lo : 908452 ≤ i) (hi : i < 1114046) :",
           "    Census.endsOkay (level4.at i).word = true := by",
           "  have g := safe_level4 i (by exact hi) (by simpa only [Nat.zero_add, firstTerminalID] using lo)",
           "  simp [Census.endsOkay,g]"]
    write(SRC/"KernelSATEndpoints.lean",["KernelGeometryRaw.Atlas",*["KernelSATEndBridge."+n for n in work[-CHAIN:]]],body)
    print(f"{len(work)} batches cover {LAST-FIRST} terminal atlas IDs")

if __name__=="__main__":main()
