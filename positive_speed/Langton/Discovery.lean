import Langton.DiscoveryTranslator
import Langton.DiscoveryDeficit
import Langton.DiscoverySharp
import Langton.DiscoverySound
import Langton.DiscoveryCertificate

/-!
# A sharp finite bound on physical discovery

The clock counts reads, so the head after n moves is not automatically
included. The bounds hold from any restart, with colours taken at restart.
This bound uses `DiscoveryCertificate`. The square-root deficit below the
half rate uses the independent `DiscoveryDeficitCertificate`.
-/

namespace Langton.Discovery

/-- Signed distinct-site bound with no finiteness hypothesis on the board. -/
theorem first_color_imbalance (c : State) (n : ℕ) :
    2 * |(firstWhite c n : ℤ) - firstBlack c n| ≤ (n : ℤ) + 7 :=
  imbalance_of_verifies potential_verified c n

/-- The sharp discovery estimate charges only the initial black sites encountered. -/
theorem read_sites_le (c : State) (n : ℕ) :
    (sites c n).card ≤ (n + 7) / 2 + 2 * firstBlack c n := by
  have h := first_color_imbalance c n
  have ha := le_abs_self ((firstWhite c n : ℤ) - firstBlack c n)
  have hsum := firstColors c n
  omega

theorem discovery_bound_of_cover (c : State) (n : ℕ) (support : Finset Point)
    (h : ∀ z, c.board z = true → z ∈ support) :
    (sites c n).card ≤ (n + 7) / 2 + 2 * support.card := by
  have hb : firstBlack c n ≤ support.card := by
    apply Finset.card_le_card
    intro p hp
    exact h p (Finset.mem_filter.mp hp).2
  have := read_sites_le c n
  omega

/-- A single stock constant works at all times. -/
theorem finite_discovery_bound (c : State) (h : FiniteInk c) (n : ℕ) :
    (sites c n).card ≤ (n + 7) / 2 + 2 * h.toFinset.card := by
  apply discovery_bound_of_cover
  exact fun z hz => h.mem_toFinset.mpr hz

/-- The upper asymptotic rate of physical discovery is at most one half. -/
theorem discovery_rate (c : State) (h : FiniteInk c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ((sites c n).card : ℝ) / n ≤ 1 / 2 + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((7 + 4 * (h.toFinset.card : ℝ)) / (2 * ε))
  filter_upwards [Filter.eventually_ge_atTop N,
    Filter.eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hc := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp
    (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
  have hb : 2 * (sites c n).card ≤ n + 7 + 4 * h.toFinset.card := by
    have := finite_discovery_bound c h n
    omega
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
  have hb' : 2 * ((sites c n).card : ℝ) ≤ n + 7 + 4 * (h.toFinset.card : ℝ) := by
    exact_mod_cast hb
  linarith

end Langton.Discovery
