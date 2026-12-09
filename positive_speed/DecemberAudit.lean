import Langton.December

/-! Fail on any unexpected axiom, including sorryAx, and on a change
in the classification of an audited theorem. -/
open Lean

run_cmd do
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let kernelOnly : List Name := [
    ``Langton.Ingress.matching_cuts,
    ``Langton.Ingress.Collision.forces,
    ``Langton.Ingress.entropy,
    ``Langton.Ingress.escape_bound,
    ``Langton.nontranslating_escape,
    ``Langton.fast_excursions_translate,
    ``Langton.Ingress.passage,
    ``Langton.fast_passage_translates,
    ``Langton.Ingress.speed_period,
    ``Langton.bounded_translating_period,
    ``Langton.Discovery.imbalance_of_verifies,
    ``Langton.Discovery.Deficit.budget_controls,
    ``Langton.Discovery.Deficit.square_bound_of_checks,
    ``Langton.Discovery.discovery_bound_attained,
    ``Langton.Markers.physical_iff,
    ``Langton.Markers.ten_counts,
    ``Langton.Markers.dictionary_size,
    ``Langton.Markers.dictionary_minimal,
    ``Langton.Markers.short_criterion,
    ``Langton.Markers.marker_criterion,
    ``Langton.Markers.recurring_defect_iff,
    ``Langton.Markers.wave_positions,
    ``Langton.Markers.wave_types,
    ``Langton.Markers.wave_defects,
    ``Langton.Markers.Records.verify_sound,
    ``Langton.wave_primitive,
    ``Langton.Wave.compose,
    ``Langton.Wave.replay_sound,
    ``Langton.Wave.cycle_sound,
    ``Langton.threeSites_card,
    ``Langton.threeSeed_finite]
  let compiled : List Name := [
    ``Langton.Discovery.potential_verified,
    ``Langton.Discovery.Deficit.prices_checked,
    ``Langton.Discovery.first_color_imbalance,
    ``Langton.Discovery.finite_discovery_bound,
    ``Langton.Discovery.discovery_rate,
    ``Langton.Discovery.sqrt_discovery_deficit,
    ``Langton.Discovery.discovery_deficit_rate,
    ``Langton.Discovery.discovery_displacement,
    ``Langton.Discovery.tail_discovery_bound,
    ``Langton.Markers.record_witnesses,
    ``Langton.Markers.record_phases,
    ``Langton.Wave.certificate_ok,
    ``Langton.threeBlack_wave,
    ``Langton.threeBlack_hasWave,
    ``Langton.threeBlack_maximal,
    ``Langton.threeBlack_primitive,
    ``Langton.threeBlack_motion,
    ``Langton.threeBlack_exit_bound,
    ``Langton.threeBlack_all_markers,
    ``Langton.threeBlack_defects,
    ``Langton.threeBlack_defect_types,
    ``Langton.threeBlack_unbounded_defects]
  for (decls, needsCompiler) in [(kernelOnly,false), (compiled,true)] do
    for decl in decls do
      let deps ← collectAxioms decl
      for ax in deps do
        unless standard.contains ax || (needsCompiler && ax == `Lean.ofReduceBool) do
          throwError "Unexpected axiom {ax} in {decl}"
      unless deps.contains `Lean.ofReduceBool == needsCompiler do
        throwError "Compiler dependency changed for {decl}"
      IO.println s!"{decl}  {deps.toList}"
  IO.println s!"Checked {kernelOnly.length} standard-only and {compiled.length} compiler-dependent declarations."

#check Langton.nontranslating_escape
#check Langton.fast_passage_translates
#check Langton.bounded_translating_period
#check Langton.Discovery.finite_discovery_bound
#check Langton.Discovery.discovery_bound_attained
#check Langton.Discovery.sqrt_discovery_deficit
#check Langton.Discovery.discovery_deficit_rate
#check Langton.Discovery.tail_discovery_bound
#check Langton.Markers.ten_counts
#check Langton.Markers.dictionary_minimal
#check Langton.Markers.record_witnesses
#check Langton.threeBlack_all_markers
#check Langton.threeBlack_defects
#check Langton.threeBlack_unbounded_defects
