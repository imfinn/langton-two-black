"""Emit the data-only mirror of the checked atlas for local forest jobs."""
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1] / "ShortestHighway"
src = base/"KernelGeometry"
out = base/"KernelGeometryRaw"
out.mkdir(exist_ok=True)
mapping={}
for level in range(5):
    names=sorted(src.glob(f"L{level}M*.lean"))
    sections=[]
    for offset in range(0,len(names),16):
        group=offset//16
        name=f"R{level}_{group:03d}"
        sections.append(name)
        imports=["ShortestHighway.KernelMacroTable"]
        if group>=3: imports.append(f"ShortestHighway.KernelGeometryRaw.R{level}_{group-3:03d}")
        body=[]
        for p in names[offset:offset+16]:
            for line in p.read_text().splitlines():
                if line.startswith(('private def ','def ','abbrev ')):
                    body.append(line)
        text='\n'.join('import '+item for item in imports)+"\n\nnamespace Highway.Census.KernelMacro.RawGeometry\n"
        (out/(name+".lean")).write_text(text+'\n'.join(body)+"\nend Highway.Census.KernelMacro.RawGeometry\n")
    tops=src/f"Level{level}.lean"
    deps=sections[-3:]
    if level: deps.append(f"Level{level-1}")
    body=[line for line in tops.read_text().splitlines() if line.startswith(('def ','abbrev '))]
    (out/tops.name).write_text('\n'.join('import ShortestHighway.KernelGeometryRaw.'+s for s in deps)+
                              "\n\nnamespace Highway.Census.KernelMacro.RawGeometry\n"+'\n'.join(body)+
                              "\nend Highway.Census.KernelMacro.RawGeometry\n")
(out/"Atlas.lean").write_text("import ShortestHighway.KernelGeometryRaw.Level4\n")
