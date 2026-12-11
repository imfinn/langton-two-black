import Langton.FiveQuadratic

/-!
# From a uniform seam estimate to the leading constant on five rows

A one-sided estimate of the number of crossings of a seam can be applied
to both orientations. Each seam then contributes at most its distance to
the nearer end plus the same additive constant. The sum determines the
quadratic term, and the explicit five-row examples supply the lower bound.
-/
namespace Langton
open Filter
open scoped Topology

namespace BoardUpper
open Finset

/-- For an interior seam at z, w counts columns on its right. -/
def SeamBound (C : ℕ) : Prop :=
  ∀ (N q : ℕ) (r : Track N q) (z : ℤ) (w : ℕ), 0 < z → z + (w : ℤ) = N →
    tally r.x z q ≤ w + C

theorem strip_estimate_of_seam {C : ℕ} (hyp : SeamBound C) (N q : ℕ) (s : State)
    (h : ∀ j ≤ q, Bounded N (sample s j)) :
    q ≤ N*N / 4 + (N-1)*C := by
  let f := trackOf N q false s h
  let g := trackOf N q true s h
  calc
    q = ∑ i ∈ range (N-1), tally f.x (↑i+1) q := (total_tally f q le_rfl).symm
    _ ≤ ∑ i ∈ range (N-1), (min (i+1) (N-(i+1)) + C) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      have hr := hyp N q f ((i:ℤ)+1) (N-(i+1)) (by omega) (by omega)
      have hl := hyp N q g (N-((i:ℤ)+1)) (i+1) (by omega) (by omega)
      have hl' : tally f.x (↑i+1) q ≤ i+1+C :=
        (reflect_tally N s (↑i+1) q) ▸ hl
      omega
    _ = _ := by rw [sum_add_distrib, total_depth, sum_const, card_range, smul_eq_mul]

end BoardUpper

open BoardUpper

/-- Includes the step exiting the board. The factor two accounts for
the interleaved vertical moves. -/
theorem fiveRows_upper_of_seam {C : ℕ} (hyp : SeamBound C) (c : State) (N t : ℕ)
    (h : ∀ i < t, InBoard N 5 (run c i).pos) :
    t ≤ 2 * (N*N / 4 + (N-1)*C) + 2 := by
  by_cases h₀ : t = 0
  · omega
  let q := (t-1)/2
  have hs : ∀ j ≤ q, Bounded N (sample c j) := by
    intro j hj
    exact h _ (by unfold q at hj; omega)
  have := strip_estimate_of_seam hyp N q c hs
  unfold q at this
  omega

theorem maxFiveExit_bound_of_seam {C : ℕ} (hyp : SeamBound C) (N : ℕ) :
    2 * maxFiveExit N ≤ N*N + 4*((N-1)*C) + 4 := by
  by_cases hn : (fiveExits N).Nonempty
  · have finite : (fiveExits N).Finite :=
      times_finite N 5 (fun _ _ _ a b => IsLeast.unique a b)
    have att : maxFiveExit N ∈ fiveExits N := Nat.sSup_mem hn finite.bddAbove
    obtain ⟨c, _, he⟩ := att
    have h := fiveRows_upper_of_seam hyp c N (maxFiveExit N)
      (fun i hi => by
        by_contra hout
        exact (not_le.mpr hi) (he.2 hout))
    omega
  · rw [maxFiveExit, Set.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- Any fixed additive constant in the seam bound gives the same limit. -/
theorem maxFiveExit_limit_of_seam {C : ℕ} (hyp : SeamBound C) :
    Tendsto (fun N : ℕ => (maxFiveExit N : ℝ) / (N : ℝ)^2) atTop (𝓝 (1/2)) := by
  have err : Tendsto (fun N : ℕ => ((2:ℝ)*C+2)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have top : Tendsto (fun N : ℕ => (1:ℝ)/2 + (2*C+2)/N) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).add err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top ?_ ?_
  · filter_upwards [eventually_ge_atTop 18] with N hn
    have h := (fiveRows_quadratic N hn).2.1
    have low : N*N ≤ 2*maxFiveExit N := by omega
    have low' : (N:ℝ)*N ≤ 2*(maxFiveExit N:ℝ) := by exact_mod_cast low
    have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    change (1:ℝ)/2 ≤ (maxFiveExit N : ℝ) / (N:ℝ)^2
    rw [le_div_iff₀ (pow_pos pos 2)]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hn
    have bound := maxFiveExit_bound_of_seam hyp N
    have weak : 2*maxFiveExit N ≤ N*N + 4*(N*C) + 4*N := by
      have := Nat.mul_le_mul_right C (Nat.sub_le N 1)
      omega
    have h : 2*(maxFiveExit N:ℝ) ≤ (N:ℝ)*N + 4*(N*C) + 4*N := by exact_mod_cast weak
    have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    change (maxFiveExit N : ℝ) / (N:ℝ)^2 ≤ (1:ℝ)/2 + (2*C+2)/N
    rw [div_le_iff₀ (pow_pos pos 2), add_mul, sq, ← mul_assoc ((2*(C:ℝ)+2)/N),
      div_mul_cancel₀ _ pos.ne']
    linarith

end Langton
