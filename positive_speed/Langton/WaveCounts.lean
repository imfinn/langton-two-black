import Langton.WaveMotion
import Langton.WavePrimitive
import Langton.MarkersCounts

/-!
These counts refer to overlapping ten-turn windows, indexed by their
starting times. The final 587 spare letters in the proven episode are
more than enough to check the windows crossing the last full block.
-/

namespace Langton

open Markers

/-- No smaller positive period fits even the finite observed episode. -/
theorem threeBlack_primitive (j p : ℕ) (hp : 0 < p) (h : p < 2752) :
    ∃ i < 27, read (threeSeed j) (167037+4160*j+i) ≠
      read (threeSeed j) (167037+4160*j+(p+i)) := by
  obtain ⟨i, hi, bad⟩ := wave_primitive hp h
  refine ⟨i, hi, ?_⟩
  rw [(threeBlack_wave j).1 i (by omega), (threeBlack_wave j).1 (p+i) (by omega)]
  exact bad

/-- Exact defect count on all full blocks, including starts in the last nine positions. -/
theorem threeBlack_defects (j : ℕ) :
    ((Finset.range ((j+8)*2752)).filter
      (fun i => legal (window (read (threeSeed j)) (167037+4160*j+i) 10) = false)).card =
        (j+8)*1324 := by
  apply wave_defects
  intro i hi
  exact (threeBlack_wave j).1 i (by omega)

/-- The actual orbit has exactly 302 distinct nonstandard ten-turn words
among starts in its first full wave block. -/
theorem threeBlack_defect_types (j : ℕ) :
    (((Finset.range 2752).filter (fun i =>
      legal (window (read (threeSeed j)) (167037+4160*j+i) 10) = false)).image
        (fun i => window (read (threeSeed j)) (167037+4160*j+i) 10)).card = 302 := by
  have hw (i : ℕ) (hi : i < 2752) :
      window (read (threeSeed j)) (167037+4160*j+i) 10 = window waveBit i 10 := by
    apply window_congr
    intro k hk
    rw [Nat.add_assoc, (threeBlack_wave j).1 (i+k) (by omega)]
  rw [← wave_types]
  apply congrArg Finset.card
  apply Finset.ext
  intro m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hi'⟩, rfl⟩
    rw [hw i hi] at hi' ⊢
    exact ⟨i, ⟨hi, hi'⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hi'⟩, rfl⟩
    refine ⟨i, ⟨hi, ?_⟩, hw i hi⟩
    rwa [hw i hi]

/-- Unbounded total defect counts already hold on orbits known to settle
onto the standard highway. No single orbit with infinitely many defects
is asserted. -/
theorem threeBlack_unbounded_defects (n : ℕ) :
    ∃ (s : State) (S : Finset Point) (t : ℕ),
      s.pos = (0,0) ∧ s.dir = .north ∧ S.card = 3 ∧
      (∀ p, s.board p = decide (p ∈ S)) ∧ Wave.Highway (run s t) ∧
      n ≤ ((Finset.range t).filter (fun i => legal (window (read s) i 10) = false)).card := by
  refine ⟨threeSeed n, threeSites n, 229376+6912*n, rfl, rfl, threeSites_card n, fun _ => rfl,
    (threeBlack_wave n).2, ?_⟩
  refine le_trans (show n ≤ (n+8)*1324 by omega) ?_
  rw [← threeBlack_defects]
  refine Finset.card_le_card_of_injOn (fun i => 167037+4160*n+i) ?_ ?_
  · intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), h⟩
  · intro a _ b _ hab
    exact Nat.add_left_cancel hab

end Langton
