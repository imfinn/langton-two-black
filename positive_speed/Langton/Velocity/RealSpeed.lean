import Langton.Velocity.Theorem
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

open Filter
open scoped Topology

namespace Langton.Velocity
noncomputable section

def escape (s : State) (n : Nat) : Nat :=
  max ((run s n).pos.x-s.pos.x).natAbs ((run s n).pos.y-s.pos.y).natAbs

def speed (s : State) (n : Nat) : ℝ := (escape s n : ℝ) / (n : ℝ)

private theorem choose_rate {c : ℝ} (hc : 0 < c) :
    ∃ k : Nat, 1 < (k:ℝ)*c := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  exact ⟨k,(div_lt_iff₀ hc).mp hk⟩

/-- The nontranslating case has genuine real limit zero in the sup norm. -/
theorem speed_tends_to_zero {s : State} (hf : FiniteSeed s) (hnt : ¬ Translating s) :
    Tendsto (speed s) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := choose_rate hε
  obtain ⟨N,hN⟩ := sublinear_of_not_translating hf hnt k
  have hnneg : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  refine ⟨max 1 N,?_⟩
  intro n hn
  have hn' : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n from by have := le_of_max_le_left hn; omega)
  obtain ⟨hx,hy⟩ := hN n (le_of_max_le_right hn)
  have he : k*escape s n ≤ n := by
    unfold escape
    rcases le_total ((run s n).pos.x-s.pos.x).natAbs
      ((run s n).pos.y-s.pos.y).natAbs with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  have hh : (k:ℝ)*speed s n ≤ 1 := by
    unfold speed
    rw [← mul_div_assoc, div_le_iff₀ hn', one_mul]
    exact_mod_cast he
  have heps : speed s n < ε := by
    by_contra h
    have hg : ε ≤ speed s n := le_of_not_gt h
    have hm := mul_le_mul_of_nonneg_left hg hnneg
    linarith
  have hs : 0 ≤ speed s n := by unfold speed; positivity
  simpa [Real.dist_eq,abs_of_nonneg hs] using heps

/-- Positive real upper speed: a fixed c>0 is achieved at arbitrarily
    late times. Otherwise, by the preceding theorem, speed tends to zero. -/
theorem positive_real_speed_forces_translation {s : State} (hf : FiniteSeed s)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ c ≤ speed s n) :
    Translating s := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨c,hc,hfar⟩ := h
  have ht := Metric.tendsto_atTop.mp (speed_tends_to_zero hf hn)
  obtain ⟨N,hN⟩ := ht c hc
  obtain ⟨n,hn,hr⟩ := hfar N
  have hbad := hN n hn
  have hs : 0 ≤ speed s n := by unfold speed; positivity
  simp [Real.dist_eq,abs_of_nonneg hs] at hbad
  exact (not_le_of_gt hbad) hr

#print axioms speed_tends_to_zero
#print axioms positive_real_speed_forces_translation

end
end Langton.Velocity
