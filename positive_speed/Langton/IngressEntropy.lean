import Langton.IngressSlowdown

/-! Sharp multiscale estimate. At scale k, divide by k(k+1) to
make the cost of an individual step telescope. The useful term is
harmonic and hence controls the logarithm of the number of scales. -/
namespace Langton.Ingress
open Finset Real

def axial (a d : Dir) : ℤ := if project a (vec d) = 0 then 0 else 1

theorem turn_balance (a d : Dir) (color : Bool) :
    4 * (if project a (vec (turn color d)) = 1 then (1:ℤ) else 0) =
      1 + 2 * project a (vec (turn color d)) + axial a (turn color d) - axial a d := by
  cases a <;> cases d <;> cases color <;> decide

theorem entries_eq (w : View) (m : ℕ) :
    4 * entries w m = m + 2 * ((w.q m:ℝ) - w.q 0) +
      (axial w.axis (run w.start m).dir:ℝ) - axial w.axis w.start.dir := by
  induction m with
  | zero => simp [entries, run]
  | succ m ih =>
    let d := (run w.start m).dir
    let e := turn (read w.start m) d
    have step : w.q (m+1) = w.q m + project w.axis (vec e) := map_add _ _ _
    have hf : forward w m ↔ project w.axis (vec e) = 1 := by unfold forward; omega
    have turn : (run w.start (m+1)).dir = e := rfl
    have h := congrArg (Int.cast (R:=ℝ)) (turn_balance w.axis d (read w.start m))
    change ((4 * (if project w.axis (vec e) = 1 then (1:ℤ) else 0) : ℤ) : ℝ) =
      ((1 + 2 * project w.axis (vec e) + axial w.axis e - axial w.axis d : ℤ) : ℝ) at h
    simp only [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero] at h
    change 4 * ((∑ t ∈ range (m+1), if forward w t then (1:ℝ) else 0)) = _
    rw [sum_range_succ, if_congr hf rfl rfl, step, turn]
    unfold entries at ih
    push_cast at h ⊢
    unfold d at h
    linarith only [h, ih]

theorem entries_bound (w : View) (m : ℕ) :
    4 * entries w m ≤ (m:ℝ) + 2 * ((w.q m:ℝ) - w.q 0) + 1 := by
  rw [entries_eq]
  have l : (0:ℝ) ≤ axial w.axis w.start.dir := by unfold axial; split <;> norm_num
  have u : (axial w.axis (run w.start m).dir:ℝ) ≤ 1 := by unfold axial; split <;> norm_num
  linarith

theorem horizon_ge (b k : ℕ) : k ≤ horizon b k := by
  have h : k ≤ scales b k := by unfold scales width; nlinarith
  exact h.trans (Nat.lt_two_pow_self.le)

theorem log_step (k : ℕ) :
    log (↑k+1+1) - log (↑k+1) ≤ 1/((k:ℝ)+1) := by
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem one_scale (w : View) (b j k m N : ℕ)
    (pk : 0 < k) (hk : k ≤ 2^j) (hm : m ≤ N)
    (fresh : ¬ Collision w m) (hn : horizon b (2^j) ^ 2 ≤ N) :
    ((b:ℝ)+1) * gain w m * (log (↑k+1+1) - log (↑k+1)) +
      2*potential w b (k+1) m / ((k:ℝ)+1) ≤
    2*potential w b k m / k +
      (allowance b j + ((b:ℝ)+1))*N * (1/(k:ℝ) - 1/((k:ℝ)+1)) := by
  have time := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hm) (allowance_nonneg b j)
  have endcap : (k:ℝ)*horizon b k ≤ N := by
    exact_mod_cast (Nat.mul_le_mul (hk.trans (horizon_ge b _)) (horizon_mono b hk)).trans
      (by rw [← sq]; exact hn)
  have basic := all_blocks w b j k m hk fresh
  unfold bill at basic
  have scale := mul_le_mul_of_nonneg_left endcap (by positivity : (0:ℝ) ≤ b+1)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (log_step k)
    (mul_nonneg (by positivity : (0:ℝ) ≤ b+1) (gain_nonneg w m))) _).trans ?_
  have pos : (0:ℝ) < k := by exact_mod_cast pk
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k*((k:ℝ)+1) by positivity)
  rw [mul_sub ((allowance b j + ((b:ℝ)+1))*N), mul_add ((k:ℝ)*(k+1)), mul_add ((k:ℝ)*(k+1)),
    mul_sub ((k:ℝ)*(k+1))]
  have div₀ (x : ℝ) : (k:ℝ)*(k+1)*x/k = ((k:ℝ)+1)*x := by field_simp; ring
  have div₁ (x : ℝ) : (k:ℝ)*(k+1)*x/(k+1) = k*x := by field_simp; ring
  simp only [← mul_div_assoc, mul_one, div₀, div₁]
  linarith only [basic, time, scale]

theorem telescope (w : View) (b j u v m N : ℕ)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 2^j) (hm : m ≤ N)
    (fresh : ¬ Collision w m) (hn : horizon b (2^j) ^ 2 ≤ N) :
    ((b:ℝ)+1) * gain w m * (log (↑v+1) - log (↑u+1)) +
      2*potential w b v m / v ≤
    2*potential w b u m / u +
      (allowance b j + ((b:ℝ)+1))*N * (1/(u:ℝ) - 1/(v:ℝ)) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have hk : k ≤ 2^j := by omega
    have step := one_scale w b j k m N (by omega) hk hm fresh hn
    rw [Nat.cast_succ]
    linarith only [step, ih hk]

theorem entropy (w : View) (b j u v m N : ℕ)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 2^j) (hm : m ≤ N)
    (fresh : ¬ Collision w m) (hn : horizon b (2^j) ^ 2 ≤ N) (large : allowance b j + ((b:ℝ)+1) ≤ u) :
    ((b:ℝ)+1) * gain w m * (log (↑v+1) - log (↑u+1)) ≤
    2*width b*entries w m + N := by
  have h := telescope w b j u v m N hu huv hv hm fresh hn
  have p := potential_upper w b u m
  have left : 2*potential w b u m / u ≤ 2*width b*entries w m := by
    rw [div_le_iff₀ (by positivity)]
    unfold scales at p
    push_cast at p
    linarith only [p]
  have right : (allowance b j + ((b:ℝ)+1))*N * (1/(u:ℝ) - 1/(v:ℝ)) ≤ N := by
    have h0 := allowance_nonneg b j
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α:=ℝ) N)]
  have drop : 0 ≤ 2*potential w b v m / v :=
    div_nonneg (mul_nonneg (by norm_num) (potential_nonneg ..)) (by positivity)
  linarith only [h,left,right,drop]

end Langton.Ingress
