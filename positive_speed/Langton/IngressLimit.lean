import Langton.IngressEntropy

/-! Explicit parameters for the escape estimate. With a fixed coding
precision a, group the scales into bands ending at 2^(a*l). Choose
the unique band containing the observation time. -/
namespace Langton.Ingress
open Real

def band (a l : ℕ) : ℕ := horizon a (2^(a*l))
def threshold (a l : ℕ) : ℕ := band a l ^ 2

theorem band_ge (a l : ℕ) (ha : 2 ≤ a) : l ≤ band a l := by
  have h : l ≤ a*l := by nlinarith
  exact h.trans (Nat.lt_two_pow_self.le.trans (horizon_ge a _))

theorem choose_band (a L N : ℕ) (ha : 2 ≤ a) (hN : threshold a L ≤ N) :
    ∃ l ≥ L, threshold a l ≤ N ∧ N < threshold a (l+1) := by
  have exists_big : ∃ t, N < threshold a (L+t) := by
    refine ⟨N+1, ?_⟩
    exact lt_of_lt_of_le (by omega : N < L+(N+1))
      ((band_ge a _ ha).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have h := Nat.find_spec exists_big
  generalize e : Nat.find exists_big = k at h
  cases k with
  | zero => simp only [Nat.add_zero] at h; omega
  | succ k =>
    have prev := Nat.find_min exists_big (show k < Nat.find exists_big by omega)
    exact ⟨L+k, by omega, le_of_not_gt prev, h⟩

theorem sq_pow (l : ℕ) (hl : 4 ≤ l) : l*l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; nlinarith

theorem enough_scales (a l : ℕ) (hl : 20*(a+4) ≤ l) :
    allowance a (a*l) + ((a:ℝ)+1) ≤ ↑((2:ℕ)^l) := by
  have h : a*l + 8*a + 17 ≤ 2^l := by
    apply le_trans _ (sq_pow l (by omega))
    nlinarith
  unfold allowance overhead width
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h' ⊢
  linarith

noncomputable def coefficient (a l : ℕ) : ℝ :=
  ((a:ℝ)+1) * (((a:ℝ)*l-l-1)*log 2)

theorem coefficient_bound (a l : ℕ) :
    coefficient a l ≤ ((a:ℝ)+1) *
      (log (↑((2:ℕ)^(a*l))+1) - log (↑((2:ℕ)^l)+1)) := by
  have upper : (2:ℝ)^l+1 ≤ 2^(l+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=l)]
  have h := log_le_log (by positivity) upper
  have g := log_le_log (by positivity : (0:ℝ) < 2^(a*l)) (le_add_of_nonneg_right zero_le_one)
  rw [log_pow] at h g
  unfold coefficient
  push_cast at h g ⊢
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h,g]

theorem coefficient_nonneg (a l : ℕ) (ha : 2 ≤ a) (hl : 20*(a+4) ≤ l) :
    0 ≤ coefficient a l := by
  have h : l+1 ≤ a*l := by nlinarith
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  unfold coefficient
  exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))

theorem coefficient_small (a l : ℕ) : coefficient a l ≤ band a l := by
  have h : (a+1)*(a*l) ≤ band a l := by
    exact (Nat.mul_le_mul (show a+1 ≤ width a by unfold width; omega)
      (Nat.lt_two_pow_self (n:=a*l)).le).trans
        (Nat.lt_two_pow_self (n:=scales a (2^(a*l)))).le
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  refine le_trans ?_ h'
  unfold coefficient
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (a:ℝ)*l*log 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.cast_nonneg (α:=ℝ) l]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

theorem log_upper (a l N : ℕ) (hN : N < threshold a (l+1)) (pos : 1 < N) :
    log (log N) ≤ ((a:ℝ)*(l+1)+(a+4)+1)*log 2 := by
  have n : (1:ℝ) < N := by exact_mod_cast pos
  have bound := log_le_log (by linarith : (0:ℝ) < N) (Nat.cast_le (α:=ℝ) |>.mpr hN.le)
  unfold threshold band horizon scales width at bound
  push_cast at bound
  rw [log_pow, log_pow] at bound
  push_cast at bound
  have hw : (a:ℝ)+4 ≤ 2^(a+4) := by exact_mod_cast (Nat.lt_two_pow_self (n:=a+4)).le
  have hi : log N ≤ (2:ℝ)^(a*(l+1)+(a+4)+1) := by
    rw [pow_succ, pow_add]
    refine bound.trans ?_
    have m := mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 2^(a*(l+1)))
    have r := mul_le_of_le_one_right (show (0:ℝ) ≤ (a+4)*2^(a*(l+1)) by positivity)
      (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    linarith only [m,r]
  have h := log_le_log (log_pos n) hi
  rw [log_pow] at h
  push_cast at h
  exact h

theorem coefficient_large (a l N : ℕ) (ha : 2 ≤ a) (hl : 20*(a+4) ≤ l)
    (hN : N < threshold a (l+1)) (pos : 1 < N) :
    ((a:ℝ)-1)*log (log N) + width a ≤ coefficient a l := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hl' : 20*((a:ℝ)+4) ≤ l := by exact_mod_cast hl
  have compare := mul_le_mul_of_nonneg_left (log_upper a l N hN pos)
    (by linarith : (0:ℝ) ≤ (a:ℝ)-1)
  have diff : 2*((a:ℝ)+4) ≤
      (a+1)*((a:ℝ)*l-l-1) - (a-1)*((a:ℝ)*(l+1)+(a+4)+1) := by
    nlinarith only [ha', mul_le_mul_of_nonneg_left hl' (by linarith : (0:ℝ) ≤ a-1),
      sq_nonneg ((a:ℝ)-2)]
  have logdiff := mul_le_mul_of_nonneg_right diff (show (0:ℝ) ≤ log 2 by positivity)
  have g := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (by positivity : (0:ℝ) ≤ (a:ℝ)+4)
  unfold coefficient width
  push_cast
  linarith only [compare,logdiff,g]

end Langton.Ingress
