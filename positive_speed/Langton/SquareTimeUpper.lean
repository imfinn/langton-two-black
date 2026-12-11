import Langton.SquareCubic
import Langton.SquareTimeClock

/-!
# A uniform first-exit upper bound for all square boards

A square of side N lies in a centred square of radius ⌊N/2⌋.
This gives a bound for arbitrary initial states, which also applies
to the unrestricted extremum in the cubic lower-bound project.
-/

namespace Langton

open SquareTime

/-- The step exiting the board counts. The start and the paint are arbitrary. -/
theorem square_exit_delannoy (N : ℕ) (s : State) (t : ℕ) (ht : FirstExit N N s t) :
    (t : ℤ) ≤ 15 * D (N/2) (N/2) := by
  apply exit_bound s ((N/2 : ℕ), (N/2 : ℕ))
  intro i hi
  have inside : InBoard N N (run s i).pos := by
    by_contra hout
    exact (not_le.mpr hi) (ht.2 hout)
  unfold InBoard at inside
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

/-- A polynomial-factor saving over a constant times 3^N.
The squared form avoids rounding and square roots. -/
theorem square_exit_upper (N : ℕ) (s : State) (t : ℕ) (ht : FirstExit N N s t) :
    (N : ℤ) * (t : ℤ)^2 ≤ 225 * (9 : ℤ)^N := by
  let r := N / 2
  have hN : (N : ℤ) ≤ 2*(r : ℤ)+1 := by dsimp [r]; omega
  have hsq : (t : ℤ)^2 ≤ (15 * D r r)^2 :=
    pow_le_pow_left₀ (by positivity) (square_exit_delannoy N s t ht) 2
  have hpow : (81 : ℤ)^r ≤ 9^N := by
    rw [show (81 : ℤ) = 9^2 by decide, ← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by dsimp [r]; omega)
  calc
    _ ≤ (2*(r : ℤ)+1) * (15 * D r r)^2 := mul_le_mul hN hsq (sq_nonneg _) (by positivity)
    _ = 225 * ((2*(r : ℤ)+1) * (D r r)^2) := by ring
    _ ≤ 225 * (9 : ℤ)^N := mul_le_mul_of_nonneg_left ((D_sq_upper r).trans hpow) (by decide)

/-- Upper bound for the same extremum as the unrestricted cubic lower bound. -/
theorem unrestricted_square_upper (N : ℕ) :
    (N : ℤ) * (unrestrictedSquareExit N : ℤ)^2 ≤ 225 * (9 : ℤ)^N := by
  by_cases h : (allSquareExits N).Nonempty
  · have finite : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have att : unrestrictedSquareExit N ∈ allSquareExits N := Nat.sSup_mem h finite.bddAbove
    obtain ⟨s, _, ht⟩ := att
    exact square_exit_upper N s _ ht
  · rw [unrestrictedSquareExit, Set.not_nonempty_iff_eq_empty.mp h]
    simp

end Langton
