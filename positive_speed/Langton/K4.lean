import Langton.K4Strip
import Langton.K4Prepared
import Langton.K4Pack

/-! # Four ranks with a fixed cap on every row and column

The capped finite theorem counts holes and vertex-disjoint four-arrow
paths. Without a cap the third term counts aligned nests alone. In both
statements the constants are uniform in the board and the recording.
-/

namespace Langton.F63.B92
open MeasureTheory Finset

/-- Contradiction on one typical component. All inputs are supplied by
the stationary construction and joint recurrence. -/
theorem Replay.four_impossible {R D L : ℕ} {A : ℕ → Recording R 4 D L}
    {x : Film} (h : Replay A x) [LocallyFiniteOrder h.Role]
    (pr : h.Priority) (esc : Escapes x) (recurs : Recurs x) (joint : Returns x) : False := by
  obtain ⟨v,W,vx,vy,width⟩ := h.transverse pr esc joint
  exact h.residue_impossible pr esc recurs vx (h.prepared_of_width esc v vx vy W width)

/-- Uniformly capped four-rank recordings cannot have vanishing hole density. -/
theorem no_sparse_four (R D L : ℕ) (A : ℕ → Recording R 4 D L) : ¬ Sparse A := by
  intro sp
  obtain ⟨μ,_,prob,_,pres,_,typical⟩ := stationary_graph A sp
  letI : IsProbabilityMeasure μ := prob
  obtain ⟨x,⟨h,_,fin,pr,esc,recurs⟩,joint⟩ := (typical.and (ae_returns pres)).exists
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc fin
  exact h.four_impossible pr esc recurs joint

/-- Every finite recording of genuine pairs under the two-axis line cap. -/
theorem four_capped (R K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      (∀ t col z, (lineAt S t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + packingNumber S R 4) :=
  Four.capped_all no_sparse_four R K

/-- No cap is imposed. The two maxima are independently taken on S.
There is no renewal-grid term. -/
theorem four_nests (R m d l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V),
      (∀ I ∈ S, Genuine c T I) →
      T ≤ C * ((holes S T).card + packingNumber S R 4 + Four.nestNumber S m d l) :=
  Four.linear_all no_sparse_four R m d l hm hl

/-- Boundary versions are charged once each. Only completed versions
need to meet the cap and only they enter the path packing. -/
theorem four_capped_censored (R K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V), Sound c T S →
      (∀ t col z, (lineAt (Four.completed S T) t col z).card ≤ K) →
      T ≤ C * ((holes S T).card + (Four.boundary S T).card +
        packingNumber (Four.completed S T) R 4) :=
  Four.capped_censored no_sparse_four R K

/-- The aligned-nest alternative for a recording with boundary versions. -/
theorem four_nests_censored (R m d l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V), Sound c T S →
      T ≤ C * ((holes S T).card + (Four.boundary S T).card +
        packingNumber (Four.completed S T) R 4 + Four.nestNumber (Four.completed S T) m d l) :=
  Four.linear_censored no_sparse_four R m d l hm hl

end Langton.F63.B92
