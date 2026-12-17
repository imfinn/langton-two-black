import Lean
import Lean.Replay

/-! Independent of the proof modules at elaboration. Use Lean's kernel to
replay the project's compiled declarations into a Mathlib-only environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Langton.K4}] {} 0
  let base ← importModules #[{module := `Mathlib}] {} 0
  let mut modules : Nat := 0
  let mut postulates : Nat := 0
  let mut skipped : Nat := 0
  let mut total := 0
  let mut env := base
  for mod in project.header.moduleNames, data in project.header.moduleData do
    if (`Langton).isPrefixOf mod then
      modules := modules + 1
      let mut defs : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if let .axiomInfo _ := c then
          -- Do not install any project postulates, including compiler
          -- auxiliaries. A proof referring to one would fail to replay.
          let name := c.name.toString
          if (name.splitOn "_elambda").length = 1 && (name.splitOn "_spec_").length = 1 then
            IO.println s!"Omitting declaration {c.name}"
          postulates := postulates + 1
          continue
        -- Exclude nonlogical code such as compiler-generated Repr helpers.
        -- These definitions are not available in the target environment.
        if c.isUnsafe || c.isPartial then
          skipped := skipped + 1
          continue
        if (env.toKernelEnv.find? c.name).isNone then
          defs := defs.insert c.name c
      -- Use the kernel environment between modules so each module has
      -- its own elaborator table of private names, as at build time.
      let checked ← env.replay defs
      env := Environment.ofKernelEnv checked.toKernelEnv
      for (n, _) in defs do
        unless (env.toKernelEnv.find? n).isSome do
          throw <| IO.userError s!"Missing declaration {n}"
      total := total + defs.size
  IO.println s!"Project modules: {modules}. Declarations replayed: {total}."
  IO.println s!"Nonlogical declarations omitted from the target environment: {skipped}."
  IO.println s!"Axiom declarations omitted from the target environment: {postulates}."
  for n in [`Langton.F63.B92.Replay.two_impossible, `Langton.F63.B92.Replay.transverse,
      `Langton.F63.B92.no_sparse_four, `Langton.F63.B92.four_capped, `Langton.F63.B92.four_nests,
      `Langton.F63.B92.four_capped_censored, `Langton.F63.B92.four_nests_censored] do
    unless !base.contains n && (env.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay passed."
