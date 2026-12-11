import Langton.FiveCertificate
import Langton.SharpAsymptotic

/-! # Exact leading constant for worst-case first exit from a five-row board -/

namespace Langton
open BoardUpper Filter Asymptotics
open scoped Topology

/-- Every seam is crossed at most its distance to the relevant end plus
a fixed constant. Reflection gives the same estimate at the other end. -/
theorem fiveRows_seam : SeamBound 227 := by
  intro N q r z w _ hz
  have h := Sharp.certified.seam (by decide) (by decide) (by decide) r z w hz
  omega

/-- Applies to every run remaining inside for the first t positions. -/
theorem fiveRows_sharp_upper (s : State) (N t : ℕ)
    (h : ∀ i < t, InBoard N 5 (run s i).pos) :
    t ≤ 2 * (N*N / 4) + 454 * (N-1) + 2 := by
  have := fiveRows_upper_of_seam fiveRows_seam s N t h
  omega

/-- Explicit two-sided error bounds, including every residue class of N. -/
theorem fiveRows_bounds (N : ℕ) (hn : 18 ≤ N) :
    N*N + 18*N ≤ 2 * maxFiveExit N + 193 ∧
    maxFiveExit N ≤ 2 * (N*N / 4) + 454 * (N-1) + 2 := by
  obtain ⟨att,lo,_⟩ := fiveRows_quadratic N hn
  obtain ⟨s,_,he⟩ := att.1
  exact ⟨lo,fiveRows_sharp_upper s N _ fun i hi => by
    by_contra hout
    exact (not_le.mpr hi) (he.2 hout)⟩

/-- The positive discrepancy from the leading quadratic term has
precisely linear order. No limiting linear coefficient is claimed. -/
theorem fiveRows_linear_remainder :
    (fun N : ℕ => (maxFiveExit N : ℝ) - (N:ℝ)^2 / 2) =Θ[atTop]
      (fun N : ℕ => (N:ℝ)) := by
  have e : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ≤ (maxFiveExit N : ℝ) - (N:ℝ)^2 / 2 ∧
      (maxFiveExit N : ℝ) - (N:ℝ)^2 / 2 ≤ 454*N := by
    filter_upwards [eventually_ge_atTop 18] with N hn
    obtain ⟨lo,hi⟩ := fiveRows_bounds N hn
    have h₁ : (N:ℝ)*N + 2*N ≤ 2*(maxFiveExit N:ℝ) := by
      exact_mod_cast (show N*N + 2*N ≤ 2*maxFiveExit N by omega)
    have h₂ : 2*(maxFiveExit N:ℝ) ≤ (N:ℝ)*N + 908*N := by
      exact_mod_cast (show 2*maxFiveExit N ≤ N*N + 908*N by omega)
    constructor <;> linarith
  constructor
  · apply IsBigO.of_bound 454
    filter_upwards [e] with N h
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      abs_of_nonneg ((Nat.cast_nonneg N).trans h.1)]
    exact h.2
  · apply IsBigO.of_bound 1
    filter_upwards [e] with N h
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      abs_of_nonneg ((Nat.cast_nonneg N).trans h.1),one_mul]
    exact h.1

theorem fiveRows_leading_constant :
    Tendsto (fun N : ℕ => (maxFiveExit N : ℝ) / (N : ℝ)^2) atTop (𝓝 (1/2)) :=
  maxFiveExit_limit_of_seam fiveRows_seam

end Langton
