import Langton.SharpCredit
import Langton.SharpLimit

/-!
# Weighted seam estimates and the five-row leading constant

A certificate with parameters `unit, cap` pays at most `cap` for every
column beyond a seam and charges at least `unit` for each complete
excursion, up to fixed additive constants. Summing over the nearer
sides of the seams gives an upper leading coefficient of `cap / unit`.
The lower limit uses the explicit two-arm witness independently.
-/
namespace Langton

open Filter
open scoped Topology

private theorem half_lower :
    ∀ᶠ N : ℕ in atTop, (1:ℝ)/2 ≤ (maxFiveExit N : ℝ) / (N : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 18] with N hn
  have h := (fiveRows_quadratic N hn).2.1
  have low : N*N ≤ 2*maxFiveExit N := by omega
  have low' : (N:ℝ)*N ≤ 2*(maxFiveExit N:ℝ) := by exact_mod_cast low
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [le_div_iff₀ (pow_pos pos 2)]
  linarith

private theorem ratio_bounded :
    IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (maxFiveExit N : ℝ) / (N:ℝ)^2) := by
  apply isBoundedUnder_of_eventually_le (a := 7)
  filter_upwards [eventually_ge_atTop 18] with N hn
  have h := (fiveRows_quadratic N hn).2.2
  have hi : maxFiveExit N ≤ 7*N^2 := by
    have : 4*(N*N/4) ≤ N*N := by omega
    nlinarith [Nat.sub_le N 1]
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_iff₀ (pow_pos pos 2)]
  exact_mod_cast hi

theorem maxFiveExit_liminf :
    (1:ℝ)/2 ≤ liminf (fun N : ℕ => (maxFiveExit N : ℝ) / (N : ℝ)^2) atTop :=
  le_liminf_of_le ratio_bounded.isCoboundedUnder_ge half_lower

namespace BoardUpper.Sharp.Checked
open Finset

variable {d : DFA} {P : Product} {unit cap slack cutoff : ℤ}
  (hc : Checked d P unit cap slack cutoff) (hu : 0 < unit) (hcap : 0 ≤ cap)
  (hcut : 0 ≤ cutoff)

include hc hu hcap hcut

private theorem tally_bound (N q : ℕ) (s : State)
    (h : ∀ j ≤ q, Bounded N (sample s j)) :
    unit * (q:ℤ) ≤ 2*cap * ((N*N / 4 : ℕ):ℤ) + ((N-1 : ℕ):ℤ) *
      (2*(slack+cutoff) + 2*unit) := by
  let f := trackOf N q false s h
  let g := trackOf N q true s h
  calc
    unit * (q:ℤ) = ∑ i ∈ range (N-1), unit * (tally f.x (↑i+1) q:ℤ) := by
      rw [← mul_sum,← Nat.cast_sum, total_tally f q le_rfl]
    _ ≤ ∑ i ∈ range (N-1),
        (2*cap * ((min (i+1) (N-(i+1)) : ℕ):ℤ) + (2*(slack+cutoff) + 2*unit)) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      rcases le_total (i+1) (N-(i+1)) with hl|hr
      · rw [min_eq_left hl]
        have bound := hc.seam hu hcap hcut g (N-((i:ℤ)+1)) (i+1) (by omega)
        have eq : tally g.x (N-((i:ℤ)+1)) q = tally f.x ((i:ℤ)+1) q :=
          reflect_tally N s ((i:ℤ)+1) q
        rwa [eq, add_assoc] at bound
      · rw [min_eq_right hr, ← add_assoc]
        exact hc.seam hu hcap hcut f ((i:ℤ)+1) (N-(i+1)) (by omega)
    _ = _ := by
      rw [sum_add_distrib,← mul_sum, ← Nat.cast_sum, total_depth, sum_const,card_range,
        nsmul_eq_mul]

omit hcap in
private theorem error_nonneg : 0 ≤ 2*(slack+cutoff) + 2*unit := by
  obtain ⟨h,l,u⟩ := hc.start false
  have := hc.cover _ _ h
  omega

/-- The factor of two covers both interleaved vertical moves and
the possible unmatched end including the exit. -/
theorem time_upper (c : State) (N t : ℕ)
    (h : ∀ i < t, InBoard N 5 (run c i).pos) :
    unit * (t:ℤ) ≤ 4 * cap * ((N*N / 4 : ℕ):ℤ) + 2*((N-1 : ℕ):ℤ) *
      (2*(slack+cutoff) + 2*unit) + 2*unit := by
  by_cases h₀ : t = 0
  · have := hc.error_nonneg hu hcut
    subst t
    rw [Nat.cast_zero,mul_zero]
    positivity
  let q := (t-1)/2
  have hs : ∀ j ≤ q, Bounded N (sample c j) := by
    intro j hj
    exact h _ (by unfold q at hj; omega)
  have h₁ := hc.tally_bound hu hcap hcut N q c hs
  have h₂ : (t:ℤ) ≤ 2 * (q:ℤ) + 2 := by unfold q; omega
  have h₃ := mul_le_mul_of_nonneg_left h₂ hu.le
  linarith only [h₁,h₃]

theorem max_upper (N : ℕ) :
    unit * (maxFiveExit N:ℤ) ≤ 4 * cap * ((N*N / 4 : ℕ):ℤ) + 2*((N-1 : ℕ):ℤ) *
      (2*(slack+cutoff) + 2*unit) + 2*unit := by
  by_cases hn : (fiveExits N).Nonempty
  · have finite : (fiveExits N).Finite :=
      times_finite N 5 (fun _ _ _ a b => IsLeast.unique a b)
    have att : maxFiveExit N ∈ fiveExits N := Nat.sSup_mem hn finite.bddAbove
    obtain ⟨c,_,he⟩ := att
    exact hc.time_upper hu hcap hcut c N _ fun i hi => by
      by_contra hout
      exact (not_le.mpr hi) (he.2 hout)
  · rw [maxFiveExit, Set.not_nonempty_iff_eq_empty.mp hn]
    have := hc.error_nonneg hu hcut
    rw [show sSup (∅ : Set ℕ) = 0 by simp,Nat.cast_zero,mul_zero]
    positivity

theorem limsup_bound :
    limsup (fun N : ℕ => (maxFiveExit N : ℝ) / (N : ℝ)^2) atTop ≤ (cap:ℝ) / unit := by
  let c := 2*(slack+cutoff) + 2*unit
  let e := 2*c + 2*unit
  have err : Tendsto (fun N : ℕ => ((e:ℝ)/unit)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have top : Tendsto (fun N : ℕ => (cap:ℝ)/unit + ((e:ℝ)/unit)/N) atTop
      (𝓝 ((cap:ℝ)/unit)) := by
    simpa using (tendsto_const_nhds (x := (cap:ℝ)/unit)).add err
  refine le_trans ?_ top.limsup_eq.le
  apply limsup_le_limsup _ (isBoundedUnder_of_eventually_ge half_lower).isCoboundedUnder_le
    top.isBoundedUnder_le
  filter_upwards [eventually_ge_atTop 1] with N hn
  have h := hc.max_upper hu hcap hcut N
  have h₁ := mul_le_mul_of_nonneg_left
    (show 4 * ((N*N / 4 : ℕ):ℤ) ≤ (N:ℤ)*N from by
      exact_mod_cast (show 4*(N*N/4) ≤ N*N by omega)) hcap
  have h₂ := mul_le_mul_of_nonneg_right
    (show ((N-1 : ℕ):ℤ) ≤ (N:ℤ) by omega) (hc.error_nonneg hu hcut)
  have h₃ := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ N by omega) hu.le
  have h₄ : unit * (maxFiveExit N:ℤ) ≤ cap * (N:ℤ)^2 + e * N := by
    unfold e c
    linarith only [h,h₁,h₂,h₃]
  have h₅ : (unit:ℝ) * maxFiveExit N ≤ (cap:ℝ) * (N:ℝ)^2 + (e:ℝ)*N := by
    exact_mod_cast h₄
  have upos : (0:ℝ) < unit := by exact_mod_cast hu
  have npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change (maxFiveExit N:ℝ) / (N:ℝ)^2 ≤ (cap:ℝ)/unit + ((e:ℝ)/unit)/N
  rw [div_le_iff₀ (pow_pos npos 2),add_mul,sq,← mul_assoc (((e:ℝ)/unit)/N),
    div_mul_cancel₀ _ npos.ne',div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    le_div_iff₀ upos]
  linarith only [h₅]

theorem limit_half (heq : 2*cap = unit) :
    Tendsto (fun N : ℕ => (maxFiveExit N : ℝ) / (N : ℝ)^2) atTop (𝓝 (1/2)) := by
  have h := hc.limsup_bound hu hcap hcut
  have eq : (cap:ℝ)/unit = 1/2 := by
    have h' : (0:ℝ) < unit := by exact_mod_cast hu
    have e : 2*(cap:ℝ) = unit := by exact_mod_cast heq
    rw [div_eq_div_iff h'.ne' (by norm_num : (2:ℝ) ≠ 0)]
    linarith
  rw [eq] at h
  exact tendsto_of_le_liminf_of_limsup_le maxFiveExit_liminf h ratio_bounded
    (isBoundedUnder_of_eventually_ge half_lower)

end BoardUpper.Sharp.Checked
end Langton
