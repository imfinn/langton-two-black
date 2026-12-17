import Langton.B92

open Langton Langton.F63 Langton.F63.B92

/- The public bound, with all parameters quantified independently of
the initial state, recording length, and selected versions. -/
example (R k m d l : ℕ) (hk : 0 < k) (hm : 2 ≤ m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
        T ≤ C * ((holes S T).card + packingNumber S R k +
            patternNumber c T S m d l (Q R k)) :=
  Langton.F63.B92.linear_all hk hm hl

#check Langton.F63.B92.stationary_graph
#check Langton.F63.B92.Replay.source_period
#check Langton.F63.B92.Replay.motion
#check Langton.F63.B92.Motion.realized
#check Langton.F63.B92.Layout.primitive_phase
#check Langton.F63.B92.Replay.repeat_sites
#check Langton.F63.B92.Replay.cofinal
#check Langton.F63.B92.Replay.transfer_grid
#check Langton.F63.B92.Grid.support_card
#check Langton.F63.B92.Pattern.spacing
#check Langton.F63.B92.Grid.palindrome
#check Langton.F63.B92.palette
#check Langton.F63.B92.grids
#check Langton.F63.B92.clear
#check Langton.F63.B92.linear_all
#check Langton.F63.B92.linear_chains

#print axioms Langton.F63.B92.stationary_graph
#print axioms Langton.F63.B92.Replay.source_period
#print axioms Langton.F63.B92.Replay.motion
#print axioms Langton.F63.B92.Motion.realized
#print axioms Langton.F63.B92.Layout.primitive_phase
#print axioms Langton.F63.B92.Replay.repeat_sites
#print axioms Langton.F63.B92.Replay.cofinal
#print axioms Langton.F63.B92.Replay.transfer_grid
#print axioms Langton.F63.B92.Grid.support_card
#print axioms Langton.F63.B92.Pattern.spacing
#print axioms Langton.F63.B92.Grid.palindrome
#print axioms Langton.F63.B92.palette
#print axioms Langton.F63.B92.grids
#print axioms Langton.F63.B92.clear
#print axioms Langton.F63.B92.linear_all
#print axioms Langton.F63.B92.linear_chains
#print axioms Langton.F63.B92.stationary
#print axioms Langton.F63.B92.Replay.no_isolated
#print axioms Langton.F63.B92.Replay.priority
#print axioms Langton.F63.B92.Replay.touches_axis
#print axioms Langton.F63.B92.Replay.common_sign
#print axioms Langton.F63.B92.Replay.outer_zero
#print axioms Langton.F63.B92.ae_fair
#print axioms Langton.F63.B92.ae_returns
#print axioms Langton.F63.B92.Replay.separated_sources
#print axioms Langton.F63.B92.Replay.source_mask
#print axioms Langton.F63.B92.Replay.source_run
#print axioms Langton.F63.B92.finite_palette
#print axioms Langton.F63.B92.Motion.primitive_spec
#print axioms Langton.F63.B92.Motion.primitive_dvd
#print axioms Langton.F63.B92.Replay.terminal_iff
#print axioms Langton.F63.B92.Replay.terminal_axis
#print axioms Langton.F63.B92.Replay.blocks
#print axioms Langton.F63.B92.Replay.Blocks.free_layer
#print axioms Langton.F63.B92.Replay.Blocks.repeat_layer
#print axioms Langton.F63.B92.Replay.Blocks.sequence
#print axioms Langton.F63.B92.Replay.Blocks.frame
#print axioms Langton.F63.B92.Replay.grid
#print axioms Langton.F63.B92.pack_recording
#print axioms Langton.F63.B92.Clear.pack
#print axioms Langton.F63.B92.Clear.residual
#print axioms Langton.F63.B92.pattern_maximum
#print axioms Langton.F63.B92.pattern_le_chain
#print axioms Langton.F63.B92.PatternPacking.chains
#print axioms Langton.F63.B92.chain_maximum
#print axioms Langton.F63.B92.Grid.spacing
#print axioms Langton.F63.B92.Clear.linear_all
#print axioms Langton.F63.B92.Clear.linear_chains
#print axioms Langton.F63.B91.transfer
#print axioms Langton.F63.B91.linear_all
