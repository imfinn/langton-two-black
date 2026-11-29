"""Emit a kernel proof for each numeric macro row, and join the checked ranges.

Small batches limit reduction memory. Every leaf is a Lean 'decide +kernel'
proof. No native evaluation is used. Imported source module names and the
KMC1 page ordering are the same as in generate_macro_forest.py.
"""
from pathlib import Path
import argparse
from generate_macro_forest import ROWS_PER_FILE, counts_and_modules

NAMESPACE = "Highway.Census.KernelMacro.Proofs"
STEM = "ShortestHighway.KernelContactProofs"
DEFAULT_SHARDS = 9


def join(parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts)//2
    return f"(range_append {join(parts[:mid])} {join(parts[mid:])})"


def generate(source, out, limit, batch, shards=DEFAULT_SHARDS):
    out.mkdir(parents=True, exist_ok=True)
    counts, modules = counts_and_modules(source,limit)
    first = 0
    result_names = []
    for n, (rank, part, module) in enumerate(modules):
        length = min(ROWS_PER_FILE, counts[rank]-part*ROWS_PER_FILE)
        tag = f"r{rank:02}p{part:04d}"
        imports = ["import ShortestHighway.KernelMacroExec",
                   "import ShortestHighway.KernelContactBatch",
                   f"import ShortestHighway.KernelContactForest.{module}"]
        if n >= shards:
            imports.append("import "+STEM+"."+modules[n-shards][2])
        lines = imports + ["", "namespace "+NAMESPACE,
              "open Highway.Census.KernelContact", "set_option Elab.async false",
              "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", "",
              f"private def test (i : Nat) := verifyRow i (Forest.{tag}.tree (i - {first}))",""]
        parts=[]
        for i in range(0,length,batch):
            k=min(batch,length-i)
            name=f"batch{i//batch}"
            parts.append(name)
            lines += [f"private theorem {name} : Range (fun i => ∃ tree, verifyRow i tree=true) {first+i} {k} :=",
                      f"  range_of_check (test:=test) (fun i pass => ⟨Forest.{tag}.tree (i-{first}),pass⟩) (by decide +kernel)",""]
        row_name=tag+"_valid"
        result_names.append(row_name)
        lines += [f"theorem {row_name} : Range (fun i => ∃ tree, verifyRow i tree=true) {first} {length} :=",
                  "  "+join(parts), "", "end "+NAMESPACE, ""]
        (out/f"{module}.lean").write_text("\n".join(lines))
        first+=length
    top=["import "+STEM+"."+mod for _,_,mod in modules[-shards:]]
    if limit==13:
        top.append("import ShortestHighway.KernelMacroChecker")
    top+=["", "namespace "+NAMESPACE, "open Highway.Census.KernelContact","set_option maxRecDepth 20000",""]
    blocks=[]
    for i in range(0,len(result_names),64):
        b=f"group{i//64}"
        blocks.append(b)
        # Explicit range endpoints keep elaboration linear in the number of leaves.
        lo=sum(min(ROWS_PER_FILE,counts[r]-p*ROWS_PER_FILE) for r,p,_ in modules[:i])
        size=sum(min(ROWS_PER_FILE,counts[r]-p*ROWS_PER_FILE) for r,p,_ in modules[i:i+64])
        top += [f"private theorem {b} : Range (fun i => ∃ tree, verifyRow i tree=true) {lo} {size} :=",
                "  "+join(result_names[i:i+64]), ""]
    top += [f"theorem certified_rows : Range (fun i => ∃ tree, verifyRow i tree=true) 0 {first} :=",
            "  "+join(blocks), ""]
    if limit==13:
        top += ["theorem kernel_prefix_coverage : Highway.Census.PrefixCoverage := by",
                "  apply full (Data.catalog.coverage (by decide) Data.blank_member ?_ shapeRep_shift",
                "    (fun i hi => by",
                "      obtain ⟨tree,ok⟩ := range_complete certified_rows i hi",
                "      exact verified_row ok))",
                "  exact ⟨[],rfl,(by simp),rfl⟩", ""]
    top += ["end "+NAMESPACE,""]
    (out/"Result.lean").write_text("\n".join(top))
    print(f"{first} rows assigned to {len(modules)} reproducible range proofs")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--limit",type=int,default=13,choices=range(1,14))
    ap.add_argument("--batch",type=int,default=16)
    ap.add_argument("--shards",type=int,default=DEFAULT_SHARDS)
    a=ap.parse_args()
    if min(a.batch,a.shards)<1:
        ap.error("batch size and shard count must be positive")
    generate(a.input,a.output,a.limit,a.batch,a.shards)


if __name__=="__main__":
    main()
