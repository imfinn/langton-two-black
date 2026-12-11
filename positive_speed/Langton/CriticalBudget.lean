import Langton.CriticalPrice

namespace Langton.Diagonal.Critical
open Finset

variable {d : Duo} {a b : ℤ}

theorem cost_small (h : d.Valid) {i : ℕ} (hi : i < d.size) : small (d.get i).cost := by
  have ok := h.2 i hi
  simp only [Duo.check] at ok
  split at ok
  · contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1

private theorem leading {x : Cost} (h : small x) : |x.val| ≤ (limit:ℝ) := by
  have ht : |(x.x:ℝ)| + 2*|(x.y:ℝ)| ≤ (limit:ℝ) := by exact_mod_cast h.1
  have hα : |alpha| ≤ 2 := by
    rw [abs_le]
    have := alpha_bounds
    unfold slow at this
    constructor <;> linarith
  unfold Cost.val
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [ht,mul_le_mul_of_nonneg_left hα (abs_nonneg (x.y:ℝ))]

noncomputable def mass (a b : ℤ) (N : ℕ) (p : Point) :=
  wt alpha a b N p + wt slow a b N p

theorem signs (a b : ℤ) (N : ℕ) (p : Point) :
    0 < wt alpha a b N p ∧ 0 < wt slow a b N p := by
  have hs : 0 < slow := by norm_num [slow]
  exact ⟨wt_pos (hs.trans_le alpha_bounds.1) _ _ _ _,wt_pos hs _ _ _ _⟩

private theorem combo (a b : ℤ) (N : ℕ) (p : Point) (u v : ℝ)
    (hu : |u| ≤ (limit:ℝ)) (hv : |v| ≤ (limit:ℝ)) :
    |wt alpha a b N p * u + wt slow a b N p * v| ≤ (limit:ℝ) * mass a b N p := by
  obtain ⟨h₁,h₂⟩ := signs a b N p
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos h₁,abs_of_pos h₂,mass,mul_add,mul_comm (limit:ℝ),
    mul_comm (limit:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu h₁.le) (mul_le_mul_of_nonneg_left hv h₂.le)

theorem head_bound (h : d.Valid) {i N : ℕ} {s : State}
    (hi : d.Seen a b s i) (hp : InBoard N N s.pos) :
    |head a b N s (d.get i).cost| ≤ (limit:ℝ) * ∑ p ∈ cells N, mass a b N p := by
  have sm := cost_small h hi.1
  apply (combo a b N s.pos _ _ (leading sm) (by exact_mod_cast sm.2 :
    |((d.get i).cost.z:ℝ)| ≤ (limit:ℝ))).trans
  refine mul_le_mul_of_nonneg_left (single_le_sum ?_ (mem_cells.mpr hp)) (by norm_num [limit])
  intro p _
  exact (add_pos (signs a b N p).1 (signs a b N p).2).le

theorem fee_bound (hs : Sign a b) (N : ℕ) (s : State) (n : ℕ)
    (inside : ∀ i ≤ n, InBoard N N (run s i).pos) :
    |∑ t ∈ range n, fee a b N (run s t).pos * tilt a b (run s t)| ≤
      (limit:ℝ) * ∑ p ∈ cells N, mass a b N p := by
  have u := tilt_bound hs (fee a b N) (cells N) s n fun i hi => mem_cells.mpr (inside i hi.le)
  apply u.trans
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  exact combo a b N p amp beta (by norm_num [amp,limit]) (by norm_num [beta,limit])

end Langton.Diagonal.Critical
