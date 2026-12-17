import Langton
import Langton.F63

/-! Public statements, core definitions and dependencies of this addition.
    The ordinary Langton entry point is imported alongside the new one. -/
open Langton.F63

#print Langton.F63.Genuine
#print Langton.F63.Valid
#print Langton.F63.Live
#print Langton.F63.Arrow
#print Langton.F63.Path
#print Langton.F63.Packing
#print Langton.F63.CompletedPath
#print Langton.F63.Low
#print Langton.F63.B91.Transfer
#print Langton.F63.Traffic.Lag
#print Langton.F63.Traffic.Control.Check

#check Langton.F63.genuine_iff
#check Langton.F63.censor
#check Langton.F63.checkPath_iff
#check Langton.F63.race_at
#check Langton.F63.effective_clock
#check Langton.F63.translation_or_chain
#check Langton.F63.arbitrarily_late_chains
#check Langton.F63.effective_packing
#check Langton.F63.equation_one
#check Langton.F63.exact_depth
#check Langton.F63.trimmed_packing
#check Langton.F63.effective_observable
#check Langton.F63.observable_test
#check Langton.F63.successive_windows
#check Langton.F63.line_occupancy
#check Langton.F63.pack_lines
#check Langton.F63.few_lines
#check Langton.F63.bounded_axis
#check Langton.F63.reduce_lines
#check Langton.F63.costly_fraction
#check Langton.F63.B91.sequence_iff
#check Langton.F63.Roles.no_stationary_counterexample
#check Langton.F63.Roles.unbounded_width
#check Langton.F63.B91.linear_of_transfer
#check Langton.F63.Traffic.mem_pairs
#check Langton.F63.Traffic.two_rows
#check Langton.F63.Traffic.traffic_max
#check Langton.F63.Traffic.omit_dates
#check Langton.F63.Traffic.exterior_traffic
#check Langton.F63.Traffic.floor_pressure
#check Langton.F63.Traffic.Control.width_four
#check Langton.F63.Traffic.Control.width_six

#print axioms Langton.F63.effectiveC
#print axioms Langton.F63.raceClock
#print axioms Langton.F63.B91.estimate_of_transfer
#print axioms Langton.F63.B91.inherits_near
#print axioms Langton.F63.B91.linear_of_transfer
#print axioms Langton.F63.B91.sequence_iff
#print axioms Langton.F63.Calls.bound_above
#print axioms Langton.F63.Calls.bound_below
#print axioms Langton.F63.Calls.max_outside
#print axioms Langton.F63.Calls.min_outside
#print axioms Langton.F63.Calls.no_global_bound
#print axioms Langton.F63.Calls.no_global_lower_bound
#print axioms Langton.F63.Clock.ranked
#print axioms Langton.F63.ColumnTrace.external_at
#print axioms Langton.F63.Roles.backward
#print axioms Langton.F63.Roles.bounded
#print axioms Langton.F63.Roles.closed
#print axioms Langton.F63.Roles.cut_bound
#print axioms Langton.F63.Roles.exclude_stationary
#print axioms Langton.F63.Roles.finite_width
#print axioms Langton.F63.Roles.forward
#print axioms Langton.F63.Roles.no_bilateral_width
#print axioms Langton.F63.Roles.no_stationary_counterexample
#print axioms Langton.F63.Roles.open_interval
#print axioms Langton.F63.Roles.represented_contacts
#print axioms Langton.F63.Roles.shared
#print axioms Langton.F63.Roles.unbounded_width
#print axioms Langton.F63.Traffic.Clean.tileLedger
#print axioms Langton.F63.Traffic.Clean.versionAt
#print axioms Langton.F63.Traffic.Clean.versions
#print axioms Langton.F63.Traffic.Control.finite
#print axioms Langton.F63.Traffic.Control.width_four
#print axioms Langton.F63.Traffic.Control.width_six
#print axioms Langton.F63.Traffic.Cut.add
#print axioms Langton.F63.Traffic.Cut.empty
#print axioms Langton.F63.Traffic.Cut.event
#print axioms Langton.F63.Traffic.Cut.mono
#print axioms Langton.F63.Traffic.Cut.outside
#print axioms Langton.F63.Traffic.Pieces.count
#print axioms Langton.F63.Traffic.Traversals.alternate
#print axioms Langton.F63.Traffic.Traversals.clean
#print axioms Langton.F63.Traffic.Visit.extreme
#print axioms Langton.F63.Traffic.Visit.parity
#print axioms Langton.F63.Traffic.Visit.phase_bound
#print axioms Langton.F63.Traffic.Visit.reflections
#print axioms Langton.F63.Traffic.Visit.straight
#print axioms Langton.F63.Traffic.Visit.transmit
#print axioms Langton.F63.Traffic.Visit.unique
#print axioms Langton.F63.Traffic.WholeAt.tile
#print axioms Langton.F63.Traffic.all_visits
#print axioms Langton.F63.Traffic.boundary
#print axioms Langton.F63.Traffic.clip
#print axioms Langton.F63.Traffic.count_whole
#print axioms Langton.F63.Traffic.discard_calls
#print axioms Langton.F63.Traffic.exterior_bound
#print axioms Langton.F63.Traffic.exterior_traffic
#print axioms Langton.F63.Traffic.floor_pressure
#print axioms Langton.F63.Traffic.group
#print axioms Langton.F63.Traffic.list_packing
#print axioms Langton.F63.Traffic.mem_pairs
#print axioms Langton.F63.Traffic.omit_dates
#print axioms Langton.F63.Traffic.opposite_pairs
#print axioms Langton.F63.Traffic.phase_cut
#print axioms Langton.F63.Traffic.tile_of_range
#print axioms Langton.F63.Traffic.traffic_bound
#print axioms Langton.F63.Traffic.traffic_max
#print axioms Langton.F63.Traffic.twice_runs
#print axioms Langton.F63.Traffic.two_rows
#print axioms Langton.F63.Traffic.visit_cost
#print axioms Langton.F63.Traffic.visit_cut
#print axioms Langton.F63.actual_return
#print axioms Langton.F63.arbitrarily_late_chains
#print axioms Langton.F63.atCall
#print axioms Langton.F63.axis_total
#print axioms Langton.F63.bounded_axis
#print axioms Langton.F63.box_card
#print axioms Langton.F63.censor
#print axioms Langton.F63.changes_in_margins
#print axioms Langton.F63.checkPath_iff
#print axioms Langton.F63.checkSeal_complete
#print axioms Langton.F63.checkSeal_iff
#print axioms Langton.F63.checkSeal_sound
#print axioms Langton.F63.clipped_prefix
#print axioms Langton.F63.clock_exists
#print axioms Langton.F63.costly_fraction
#print axioms Langton.F63.costly_mul
#print axioms Langton.F63.costly_of_no_pair
#print axioms Langton.F63.covered
#print axioms Langton.F63.depth_le
#print axioms Langton.F63.detected
#print axioms Langton.F63.effective_clock
#print axioms Langton.F63.effective_observable
#print axioms Langton.F63.effective_observed
#print axioms Langton.F63.effective_packing
#print axioms Langton.F63.enclosed_launch
#print axioms Langton.F63.enclosed_run
#print axioms Langton.F63.end_unique
#print axioms Langton.F63.equation_one
#print axioms Langton.F63.eventual_iff_seal
#print axioms Langton.F63.exact_depth
#print axioms Langton.F63.external_column
#print axioms Langton.F63.external_column_pair
#print axioms Langton.F63.far_after
#print axioms Langton.F63.far_before
#print axioms Langton.F63.few_lines
#print axioms Langton.F63.finite_enclosed
#print axioms Langton.F63.finite_launch
#print axioms Langton.F63.finite_observable
#print axioms Langton.F63.finite_observable_window
#print axioms Langton.F63.finite_packing
#print axioms Langton.F63.first_in
#print axioms Langton.F63.founders_finish
#print axioms Langton.F63.free_clip
#print axioms Langton.F63.free_mono
#print axioms Langton.F63.free_ranked
#print axioms Langton.F63.free_reverse
#print axioms Langton.F63.full_ledger
#print axioms Langton.F63.genuine
#print axioms Langton.F63.genuine_iff
#print axioms Langton.F63.height_add
#print axioms Langton.F63.height_neg_coeff
#print axioms Langton.F63.holes_empty
#print axioms Langton.F63.holes_sdiff
#print axioms Langton.F63.ink_run
#print axioms Langton.F63.internal
#print axioms Langton.F63.inverse_pos
#print axioms Langton.F63.inverse_run
#print axioms Langton.F63.inverse_run_pos
#print axioms Langton.F63.inverse_step
#print axioms Langton.F63.last_in
#print axioms Langton.F63.late_mask_bound
#print axioms Langton.F63.late_path
#print axioms Langton.F63.ledger
#print axioms Langton.F63.ledger_image
#print axioms Langton.F63.line_charge
#print axioms Langton.F63.line_occupancy
#print axioms Langton.F63.line_pair
#print axioms Langton.F63.live_unique
#print axioms Langton.F63.margin_card
#print axioms Langton.F63.maximum_exists
#print axioms Langton.F63.mem_lineAt
#print axioms Langton.F63.mem_packings
#print axioms Langton.F63.next_arrow
#print axioms Langton.F63.observable_test
#print axioms Langton.F63.observed
#print axioms Langton.F63.observed_to_completed
#print axioms Langton.F63.pack_lines
#print axioms Langton.F63.pack_nests
#print axioms Langton.F63.pack_rank
#print axioms Langton.F63.packing_count
#print axioms Langton.F63.pairTest_iff
#print axioms Langton.F63.pair_occupancy
#print axioms Langton.F63.path_size
#print axioms Langton.F63.path_strict
#print axioms Langton.F63.peel_bound
#print axioms Langton.F63.peel_last
#print axioms Langton.F63.peel_step
#print axioms Langton.F63.peel_with_holes
#print axioms Langton.F63.previous_arrow
#print axioms Langton.F63.previous_white
#print axioms Langton.F63.price
#print axioms Langton.F63.queried_live
#print axioms Langton.F63.race_at
#print axioms Langton.F63.ranked_count
#print axioms Langton.F63.ranked_no_path
#print axioms Langton.F63.ranked_of_no_path
#print axioms Langton.F63.recurrent_fibers
#print axioms Langton.F63.recurrent_heights
#print axioms Langton.F63.recurrent_level
#print axioms Langton.F63.recurrent_reroots
#print axioms Langton.F63.reduce_lines
#print axioms Langton.F63.reroot_preserves
#print axioms Langton.F63.restart_founders
#print axioms Langton.F63.return_bound_of_seal
#print axioms Langton.F63.reverse_call
#print axioms Langton.F63.reverse_clock
#print axioms Langton.F63.same_mask_prefix
#print axioms Langton.F63.short_radius
#print axioms Langton.F63.short_run
#print axioms Langton.F63.site_paint_balance
#print axioms Langton.F63.split_bound
#print axioms Langton.F63.straddling
#print axioms Langton.F63.successive_windows
#print axioms Langton.F63.sup_run
#print axioms Langton.F63.sup_symm
#print axioms Langton.F63.terminates
#print axioms Langton.F63.threshold
#print axioms Langton.F63.translates_of_late_bound
#print axioms Langton.F63.translates_of_many_masks
#print axioms Langton.F63.translates_of_prefix
#print axioms Langton.F63.translation_or_chain
#print axioms Langton.F63.trimmed_bound
#print axioms Langton.F63.trimmed_packing
#print axioms Langton.F63.unchanged
#print axioms Langton.LinePaint.across_line
#print axioms Langton.LinePaint.displacement_cost
#print axioms Langton.LinePaint.line_invariant
#print axioms Langton.LinePaint.two_column_changes
#print axioms Langton.LinePaint.two_paint_changes
#print axioms Langton.LinePaint.two_row_changes
