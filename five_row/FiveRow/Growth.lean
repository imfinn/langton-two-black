import FiveRow.Padding

namespace FiveRow

private theorem width_strict (n : ℕ) : width n < width (n+1) := by
  dsimp [width, halfWidth]
  nlinarith

private theorem bracket (N : ℕ) (h : 26 ≤ N) :
    ∃ n, 2 ≤ n ∧ width n ≤ N ∧ N < width (n+1) := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨2, by decide, by decide, by decide⟩
  | succ k _ ih =>
    obtain ⟨n, hn, low, high⟩ := ih
    by_cases mid : width (n+1) ≤ k+1
    · refine ⟨n+1, by omega, mid, ?_⟩
      have := width_strict (n+1)
      omega
    · exact ⟨n, hn, by omega, by omega⟩

/-- The ratio at width 41 bounds from below every interval between consecutive
constructed widths. Counts and widths are integral, so the last width in an
interval is one less than the next constructed width. -/
private theorem ratio_squared (N n : ℕ) (hn : 2 ≤ n) (hi : N < width (n+1)) :
    1103^2 * N^3 ≤ 41^3 * (time n)^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let w := 2*k^2+18*k+41
  have hw : width (2+k+1) = w+1 := by dsimp [w, width, halfWidth]; ring
  have hcube := Nat.pow_le_pow_left (show N ≤ w by omega) 3
  have hx : 3309^2 * w^3 ≤ 41^3 * (3 * time (2+k))^2 := by
    rw [three_time]
    dsimp [w]
    ring_nf
    omega
  calc
    1103^2 * N^3 ≤ 1103^2 * w^3 := Nat.mul_le_mul_left _ hcube
    _ ≤ 41^3 * (time (2+k))^2 := by ring_nf at hx ⊢; omega

/-- Right padding gives the same first exit, with a uniform coefficient attained
at the last width before the second constructed board. -/
theorem padded_lower_bound_from_family
    (family : ∀ n, 2 ≤ n → Cell.FirstExitAt (Cell.start n) (time n)
      (↑(halfWidth n + 2*n + 3)) 5 .north)
    (size : ∀ n, 2 ≤ n → (initialMasks n).length = width n)
    (N : ℕ) (hN : 26 ≤ N) :
    ∃ (s : Cell.State) (t : ℕ) (x : ℤ), s.masks.length = N ∧
      Cell.FirstExitAt s t x 5 .north ∧ (1103 / (41 * Real.sqrt 41)) * (N : ℝ) * Real.sqrt N ≤ t := by
  obtain ⟨n, hn, lo, hi⟩ := bracket N hN
  let extra := List.replicate (N - width n) 0
  refine ⟨Cell.pad (Cell.start n) extra, time n, _,
    ?_, (family n hn).pad_right (by decide) extra, ?_⟩
  · simp only [Cell.pad, Cell.start, extra, List.length_append, List.length_replicate, size n hn]
    omega
  · have hc : (1103:ℝ)^2 * (N:ℝ)^3 ≤ 41^3 * (time n:ℝ)^2 := by
      exact_mod_cast ratio_squared N n hn hi
    have h : (1103*(N:ℝ)*Real.sqrt N)^2 ≤ (41*Real.sqrt 41*(time n:ℝ))^2 := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ N),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 41)]
      linarith only [hc]
    have hle := le_of_sq_le_sq h (by positivity)
    have den : (0:ℝ) < 41 * Real.sqrt 41 := by positivity
    calc
      _ = (1103*(N:ℝ)*Real.sqrt N)/(41*Real.sqrt 41) := by ring
      _ ≤ time n := (div_le_iff₀ den).mpr (by linarith only [hle])

/-- The original quarter-coefficient estimate follows from the sharper bound. -/
theorem all_widths_from_family
    (family : ∀ n, 2 ≤ n → Cell.FirstExitAt (Cell.start n) (time n)
      (↑(halfWidth n + 2*n + 3)) 5 .north)
    (size : ∀ n, 2 ≤ n → (initialMasks n).length = width n)
    (N : ℕ) (hN : 26 ≤ N) :
    ∃ (s : Cell.State) (t : ℕ) (x : ℤ), s.masks.length = N ∧
      Cell.FirstExitAt s t x 5 .north ∧ (N : ℝ) * Real.sqrt N / 4 ≤ t := by
  obtain ⟨s, t, x, hsize, hexit, htime⟩ := padded_lower_bound_from_family family size N hN
  have hroot : Real.sqrt 41 ≤ 7 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
    nlinarith
  have hcoeff : (1/4 : ℝ) ≤ 1103 / (41 * Real.sqrt 41) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  refine ⟨s, t, x, hsize, hexit, le_trans ?_ htime⟩
  calc
    (N : ℝ) * Real.sqrt N / 4 = (1/4 : ℝ) * N * Real.sqrt N := by ring
    _ ≤ _ := by gcongr

end FiveRow
