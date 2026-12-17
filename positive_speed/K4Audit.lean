import Langton.K4

open Langton Langton.F63 Langton.F63.B92

-- Inspect the hypotheses and expand the definitions of genuine
-- matching, per-line occupancy and both types of packing.
#check B92.Replay.two_impossible
#check B92.broken_bound
#check B92.Replay.width_or_crop
#check B92.Replay.transverse
#check B92.Replay.prepared_of_width
#check B92.no_sparse_four
#check B92.four_capped
#check B92.four_nests
#check B92.four_capped_censored
#check B92.four_nests_censored
#print Langton.F63.Genuine
#print Langton.F63.lineAt
#print Langton.F63.active
#print Langton.F63.holes
#print Langton.F63.Arrow
#print Langton.F63.Path
#print Langton.F63.Packing
#print Langton.F63.LineNest
#print Langton.F63.NestPair
#print Langton.F63.NestPacking

-- Recheck the public results at the exact statement types of interest.
example (R K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      (∀ t col z, (lineAt S t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + packingNumber S R 4) :=
  four_capped R K

example (R m d l : ℕ) (hm : 2 ≤ m) (hl : 1 ≤ l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R 4 + Four.nestNumber S m d l) :=
  four_nests R m d l (by omega) hl

#print axioms B92.stationary_graph
#print axioms B92.Recording.selected_heavy_count
#print axioms B92.Replay.fewer_contacts
#print axioms B92.Replay.root_column_bound
#print axioms B92.Replay.widen_two
#print axioms B92.Replay.two_impossible
#print axioms B92.no_sparse_two
#print axioms K4.almost_invariant
#print axioms B92.Slice.invariant
#print axioms B92.broken_bound
#print axioms B92.Replay.middle_degree
#print axioms K4.role_ball
#print axioms K4.volume
#print axioms K4.small_boundary
#print axioms K4.crop
#print axioms B92.Replay.width_or_crop
#print axioms B92.Replay.restrict_two
#print axioms B92.Replay.extreme_internal
#print axioms B92.landing_bound
#print axioms B92.Recording.middle_payment
#print axioms B92.Replay.external_witness
#print axioms B92.deep_traffic
#print axioms B92.Replay.inverse_period
#print axioms B92.Replay.common_normal
#print axioms B92.Replay.extreme_bands
#print axioms B92.Replay.transverse
#print axioms B92.Replay.column_calls_of_width
#print axioms B92.Replay.held_iff
#print axioms B92.Replay.entry_color
#print axioms B92.Replay.endsOn_color
#print axioms B92.Replay.dates_for_role
#print axioms B92.Replay.Dates.boundary
#print axioms B92.Replay.same_ink
#print axioms B92.Replay.match_dates
#print axioms B92.Replay.same_eastern
#print axioms B92.Replay.find_seams
#print axioms B92.Replay.global_period
#print axioms B92.Replay.prepared_of_width
#print axioms K4.Descent.bounded
#print axioms B92.Replay.held_bound
#print axioms B92.Replay.residues_bounded
#print axioms B92.Replay.residue_impossible
#print axioms B92.Replay.four_impossible
#print axioms B92.no_sparse_four
#print axioms B92.Four.nest_maximum
#print axioms B92.Four.holes_completed
#print axioms B92.four_capped
#print axioms B92.four_nests
#print axioms B92.four_capped_censored
#print axioms B92.four_nests_censored
