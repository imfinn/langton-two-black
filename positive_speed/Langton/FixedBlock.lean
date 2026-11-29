import Langton.Window

namespace Langton

private theorem front_attained (w : Window) (u v : ℕ) (huv : u ≤ v) :
    w.H u < w.H v → ∃ j, u < j ∧ j ≤ v ∧ w.q j = w.H v := by
  induction v, huv using Nat.le_induction with
  | base =>
      intro h
      exact False.elim (lt_irrefl _ h)
  | succ v huv ih =>
      intro h
      change w.H u < max (w.H v) (w.q (v+1)) at h
      change ∃ j, u < j ∧ j ≤ v+1 ∧ w.q j = max (w.H v) (w.q (v+1))
      by_cases hnew : w.H v ≤ w.q (v+1)
      · rw [max_eq_right hnew]
        exact ⟨v+1, by omega, le_rfl, rfl⟩
      · rw [max_eq_left (le_of_lt (lt_of_not_ge hnew))] at h ⊢
        obtain ⟨j, hju, hjv, hjq⟩ := ih h
        exact ⟨j, hju, by omega, hjq⟩

private theorem position_lipschitz (w : Window) (i j : ℕ) (hij : i ≤ j) :
    -((j : ℤ) - (i : ℤ)) ≤ w.q j - w.q i ∧
      w.q j - w.q i ≤ (j : ℤ) - (i : ℤ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
      have hstep : -1 ≤ w.q (j+1) - w.q j ∧ w.q (j+1) - w.q j ≤ 1 :=
        project_step w.axis w.start j
      omega

private theorem suffix_q (w : Window) (u v : ℕ) : (w.suffix u).q v = w.q (u+v) := by
  simp only [Window.q, Window.suffix, run_add]

private theorem gain_add (w : Window) (u v : ℕ) :
    gain w (u+v) = gain w u + gain (w.suffix u) v := by
  unfold gain
  rw [suffix_front]
  change (↑(w.H (u+v) - w.ceiling) : ℝ) =
    ↑(w.H u - w.ceiling) + ↑(w.H (u+v) - w.H u)
  push_cast
  ring

private theorem deep_add (w : Window) (u v b : ℕ) :
    deep w (u+v) b = deep w u b + deep (w.suffix u) v b := by
  have split : (deepSteps w (u+v) b).card =
      (deepSteps w u b).card + (deepSteps (w.suffix u) v b).card := by
    simp only [deepSteps, Finset.card_filter, Finset.sum_range_add, suffix_q, suffix_front,
      Nat.add_assoc]
  unfold deep
  rw [split, Nat.cast_add]

/-- Bill each full block only for its steps outside the deep-step set.
A final block of length less than `N` costs at most `D * N`. -/
theorem fixed_block_proved : FixedBlockObligation := by
  intro N A D hN hA hD short w n b hb
  have bill (w : Window) : D * gain w N ≤ A * ((N : ℝ) - deep w N b) := by
    by_cases empty : deepSteps w N b = ∅
    · simpa [deep, empty] using short w
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have arrival : i < N ∧ w.q (i+1) = w.q i - 1 ∧ (b : ℤ) ≤ w.H (i+1) - w.q (i+1) := by
        simpa [deepSteps] using hi
      have flat := deep_block_flat w.q w.H 0 N (i+1) N b (front_mono ..)
        (front_attained w) (position_lipschitz w) (by omega) (by omega) (by omega) arrival.2.2 hb
      change w.ceiling = w.H N at flat
      have zero : gain w N = 0 := by simp [gain, ← flat]
      rw [zero, mul_zero]
      exact mul_nonneg hA (sub_nonneg.mpr (deep_le w N b))
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
      by_cases small : n < N
      · have hgain : gain w n ≤ (N : ℝ) := (gain_le w n).trans (by exact_mod_cast small.le)
        exact (mul_le_mul_of_nonneg_left hgain hD.le).trans
          (le_add_of_nonneg_left (mul_nonneg hA (sub_nonneg.mpr (deep_le w n b))))
      · let rest := n - N
        have hrest : rest < n := by dsimp [rest]; omega
        have hsplit : N + rest = n := by dsimp [rest]; omega
        have cost := add_le_add (bill w) (ih rest hrest (w.suffix N))
        rw [← hsplit, gain_add, deep_add, Nat.cast_add]
        nlinarith only [cost]

end Langton
