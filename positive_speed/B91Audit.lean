import Langton.B91Max

open Langton.F63 Langton.F63.B91

example (R k D L : ℕ) : Langton.F63.B91.Transfer R k D L :=
  Langton.F63.B91.transfer R k D L

#check Langton.F63.B91.stationary_graph
#check Langton.F63.B91.Replay.next_read
#check Langton.F63.B91.Replay.orbit_iff
#check Langton.F63.B91.Replay.impossible
#check Langton.F63.B91.no_sparse
#check Langton.F63.B91.transfer
#check Langton.F63.B91.estimate
#check Langton.F63.B91.linear
#check Langton.F63.B91.maxima
#check Langton.F63.B91.mixed
#check Langton.F63.B91.no_restoration
#check Langton.F63.B91.hole_pos
#check Langton.F63.B91.linear_all

#print axioms Langton.F63.B91.compact_law
#print axioms Langton.F63.B91.stationary
#print axioms Langton.F63.B91.Replay.exact_date
#print axioms Langton.F63.B91.Replay.paired
#print axioms Langton.F63.B91.Replay.orbit_iff
#print axioms Langton.F63.B91.Replay.calendar_free
#print axioms Langton.F63.B91.Replay.next_read
#print axioms Langton.F63.B91.Replay.identify_bijective
#print axioms Langton.F63.B91.Replay.identify_walk
#print axioms Langton.F63.B91.Replay.identify_site
#print axioms Langton.F63.B91.Replay.identify_color
#print axioms Langton.F63.B91.Replay.identify_heading
#print axioms Langton.F63.B91.Replay.identify_order
#print axioms Langton.F63.B91.Replay.no_isolated
#print axioms Langton.F63.B91.Replay.columnCap
#print axioms Langton.F63.B91.opposite_ends
#print axioms Langton.F63.B91.ae_escapes
#print axioms Langton.F63.B91.Replay.contact
#print axioms Langton.F63.B91.Replay.finite_intervals
#print axioms Langton.F63.B91.ae_recurs
#print axioms Langton.F63.B91.Replay.repeat_rank
#print axioms Langton.F63.B91.Replay.priority
#print axioms Langton.F63.B91.Replay.common_sign
#print axioms Langton.F63.B91.Replay.degree
#print axioms Langton.F63.B91.Replay.cover
#print axioms Langton.F63.no_quadrant
#print axioms Langton.F63.B91.stationary_graph
#print axioms Langton.F63.B91.Replay.impossible
#print axioms Langton.F63.B91.no_sparse
#print axioms Langton.F63.B91.transfer
#print axioms Langton.F63.B91.residual
#print axioms Langton.F63.B91.estimate
#print axioms Langton.F63.B91.linear
#print axioms Langton.F63.nest_maximum_exists
#print axioms Langton.F63.B91.pair_set_iff
#print axioms Langton.F63.B91.maxima
#print axioms Langton.F63.B91.maximal_iff
#print axioms Langton.F63.B91.mixed_exists
#print axioms Langton.F63.B91.mixed_charge
#print axioms Langton.F63.B91.mixed
#print axioms Langton.F63.B91.no_restoration
#print axioms Langton.F63.B91.hole_pos
#print axioms Langton.F63.B91.linear_all
