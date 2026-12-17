import Langton.B92Base

/-! # Dates of a role within an oriented closed half-plane -/

namespace Langton.F63.B92.Replay

def east (b : Bool) (z : Point) : ℤ := if b then z.1 else -z.1

/-- The complete chronological list of calls from the first entry onwards,
with a new entry at the boundary following every excursion outside. -/
structure Dates (x : Film) (w : Word) (b : Bool) (c : ℤ) where
  time : ℕ → ℤ
  strict : StrictMono time
  inside : ∀ n, c ≤ east b (pos x (w*tick^(time n)))
  allIn : ∀ t : ℤ, c ≤ east b (pos x (w*tick^t)) → ∃ n, time n = t
  start : east b (pos x (w*tick^(time 0))) = c
  step : ∀ n, c ≤ east b (pos x (w*tick^(time n + 1))) → time (n+1) = time n + 1
  resume : ∀ n, east b (pos x (w*tick^(time n + 1))) < c →
    east b (pos x (w*tick^(time (n+1)))) = c

end Langton.F63.B92.Replay
