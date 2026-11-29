import Lean.Util.CollectAxioms
import HighwayCertificate
import ShortestHighway.PhysicalScope
import ShortestHighway.SixAdmissions
import ShortestHighway.Census.Table
import ShortestHighway.Checkerboard

#check Highway.standard_highway_is_shortest
#check Highway.translating_period_ge_104
#check Highway.standard_from_of_period_104
#print Highway.ShortestHighwayTheorem
#print Highway.Attainable
#print Highway.Translates
#print Highway.StandardFrom

#print axioms Highway.standard_highway_is_shortest
#print axioms Highway.Census.coverage_unconditional
#print axioms Highway.translating_period_ge_104
#print axioms Highway.standard_from_of_period_104
#print axioms Highway.Census.KernelMacro.Proofs.kernel_prefix_coverage
#print axioms Highway.Census.KernelMacro.verified_row
#print axioms Highway.Census.KernelMacro.rawAtlas_valid
#print axioms Highway.KernelCensus.atlas_terminal_safe
#print axioms Highway.minimum_of_prefix_coverage
#print axioms Highway.standardSeed_translates
#print axioms Highway.standard_period_dvd
#print axioms Highway.blankStart_standard
#print axioms Highway.translates_of_positions
#print axioms Highway.Crossing.fiftyTwo_le_period
#print axioms Highway.Census.table_valid
#print axioms Highway.checkerboard_translates

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Highway.standard_highway_is_shortest, ``Highway.translating_period_ge_104,
                ``Highway.standard_from_of_period_104, ``Highway.Census.coverage_unconditional] do
    let extra := (← collectAxioms decl).filter (fun name => !allowed.contains name)
    unless extra.isEmpty do throwError "{decl} depends on additional axioms {extra}"
