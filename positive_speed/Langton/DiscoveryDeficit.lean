import Langton.DiscoveryDeficitSpan
import Langton.DiscoveryDeficitCertificate

/-!
# A square-root deficit for physical discovery

A single potential pays for the growth of either diagonal span. Within
the rectangle in (x+y,x−y) coordinates only parity-compatible positions
are occupied. Combining the two estimates gives a uniform finite bound
and a lower asymptotic coefficient 1/2 for (n−2R)/√n.
-/
namespace Langton.Discovery.Deficit

private def pack (u v : ℤ) (p : Point) : ℕ × ℕ :=
  ((p.1 + p.2 - u).toNat, (p.1 - p.2 - v).toNat / 2)

/-- Once the first coordinate is fixed, the second moves in steps of two. -/
private theorem rectangle (S : Finset Point) (b : ℤ) (hb : 0 ≤ b)
    (hs : ∀ (f : Normal), ∀ p ∈ S, ∀ q ∈ S, level f p - level f q ≤ b) :
    2 * (S.card : ℤ) ≤ (b+1)*(b+2) := by
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun z => z.1 + z.2) hne
    obtain ⟨q, hq, hmin'⟩ := S.exists_min_image (fun z => z.1 - z.2) hne
    let box := Finset.range (b.toNat+1) ×ˢ Finset.range (b.toNat/2+1)
    have hc : S.card ≤ box.card := by
      apply Finset.card_le_card_of_injOn (pack (p.1+p.2) (q.1-q.2))
      · intro z hz
        have h₁ := hs (false,false) z hz p hp
        have h₂ := hs (false,true) z hz q hq
        simp [level] at h₁ h₂
        simp only [box, Finset.mem_product, Finset.mem_range, pack]
        omega
      · intro x hx y hy hxy
        have hx₁ := hmin x hx
        have hx₂ := hmin' x hx
        have hy₁ := hmin y hy
        have hy₂ := hmin' y hy
        simp only [pack, Prod.mk.injEq] at hxy
        apply Prod.ext <;> omega
    simp only [box, Finset.card_product, Finset.card_range] at hc
    have hc' : (S.card : ℤ) ≤ ((b.toNat : ℤ)+1)*(((b.toNat/2 : ℕ):ℤ)+1) := by
      exact_mod_cast hc
    have hmul := mul_le_mul_of_nonneg_left
      (by omega : 2 * (((b.toNat/2 : ℕ):ℤ)+1) ≤ b+2) (by omega : 0 ≤ b+1)
    rw [Int.toNat_of_nonneg hb] at hc'
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

theorem square_bound_of_checks {t : Cost} (ht : checks t = true)
    (c : State) (h : FiniteInk c) (n : ℕ) :
    0 ≤ width c n h.toFinset.card ∧
    (n : ℤ) ≤ (width c n h.toFinset.card + 2)^2 := by
  have hb := width_nonneg ht c h n
  have ha := rectangle (sites c n) _ hb
    (fun f _ hp _ hq => diagonal_span ht c h n f hp hq)
  have hg : gap c n ≤ width c n h.toFinset.card := by
    unfold width at *
    omega
  unfold gap at hg
  exact ⟨hb, by nlinarith⟩

end Langton.Discovery.Deficit

namespace Langton.Discovery
open Deficit

/-- A finite bound that depends on initial stock only, independent of diameter. -/
theorem sqrt_discovery_deficit (c : State) (h : FiniteInk c) (n : ℕ) :
    Real.sqrt n ≤ 2 * ((n : ℝ) - 2 * (sites c n).card) + 169 * h.toFinset.card + 231 := by
  obtain ⟨hb,hn⟩ := square_bound_of_checks prices_checked c h n
  have hh : Real.sqrt n ≤ (width c n h.toFinset.card : ℝ) + 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast hn⟩
  unfold width gap at hh
  push_cast at hh
  linarith

/-- Equivalently the lower limit of (n−2R(n))/√n is at least 1/2.
No eventual translation or speed hypothesis enters the estimate. -/
theorem discovery_deficit_rate (c : State) (h : FiniteInk c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 / 2 - ε ≤ ((n : ℝ) - 2 * (sites c n).card) / Real.sqrt n := by
  let C := 169 * (h.toFinset.card : ℝ) + 231
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / (2*ε))^2)
  filter_upwards [Filter.eventually_ge_atTop N,
    Filter.eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hh : C / (2*ε) < Real.sqrt n := by
    have he : (C / (2*ε))^2 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))
    have hn₀ := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  have he := (div_lt_iff₀ (by positivity : 0 < 2*ε)).mp hh
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt n)).mpr
  unfold C at he
  linarith [sqrt_discovery_deficit c h n]

end Langton.Discovery
