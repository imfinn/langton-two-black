import Langton.IngressScale

/-! Charge only the forward steps. The normalized potentials decrease
as the scale cutoff rises. Their successive differences telescope. -/
namespace Langton.Ingress
open Finset

theorem horizon_pos (b k : ℕ) : 0 < horizon b k := by unfold horizon; positivity

theorem horizon_mono (b : ℕ) : Monotone (horizon b) := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (width b) hij)

theorem weight_nonneg (d : ℤ) (k : ℕ) : 0 ≤ weight d k := by
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem weight_upper (d : ℤ) (k : ℕ) : weight d k ≤ k := by
  calc
    _ ≤ ∑ _i ∈ range k, (1:ℝ) := by
      unfold weight
      apply sum_le_sum
      intro i _
      split <;> norm_num
    _ = _ := by simp

theorem stable (d : ℤ) (b k : ℕ) (h : d < horizon b k) :
    weight d (scales b (k+1)) = weight d (scales b k) := by
  have hd : d < (2:ℤ)^(scales b k) := by simpa [horizon] using h
  unfold weight
  rw [show scales b (k+1) = scales b k + width b by simp [scales, Nat.mul_succ],
    sum_range_add, add_eq_left]
  apply sum_eq_zero
  intro i _
  exact if_neg (not_le.mpr (hd.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))))

theorem weight_step (d : ℤ) (b k : ℕ) :
    (k:ℝ)*weight d (scales b (k+1)) ≤ ((k:ℝ)+1)*weight d (scales b k) := by
  rcases lt_or_ge d (horizon b k : ℤ) with h|h
  · rw [stable d b k h]
    linarith only [weight_nonneg d (scales b k)]
  · have hd : (2:ℤ)^(scales b k) ≤ d := by simpa [horizon] using h
    have eq : weight d (scales b k) = scales b k := by
      calc
        _ = ∑ _i ∈ range (scales b k), (1:ℝ) := by
          apply sum_congr rfl
          intro i hi
          exact if_pos ((pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le).trans hd)
        _ = _ := by simp
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (weight_upper ..) (Nat.cast_nonneg k)).trans ?_
    unfold scales
    push_cast
    exact le_of_eq (by ring)

noncomputable def entries (w : View) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, if forward w t then (1:ℝ) else 0

theorem potential_nonneg (w : View) (b k n : ℕ) : 0 ≤ potential w b k n := by
  apply sum_nonneg
  intro t _
  unfold charge
  split <;> first | exact weight_nonneg .. | exact le_rfl

theorem potential_upper (w : View) (b k n : ℕ) :
    potential w b k n ≤ scales b k * entries w n := by
  unfold potential entries
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  unfold charge
  split <;> simp [weight_upper]

noncomputable def bill (w : View) (b k n : ℕ) : ℝ :=
  ((k:ℝ)+1) * potential w b k n - k * potential w b (k+1) n

theorem bill_nonneg (w : View) (b k n : ℕ) : 0 ≤ bill w b k n := by
  unfold bill potential
  rw [sub_nonneg, mul_sum, mul_sum]
  apply sum_le_sum
  intro t _
  unfold charge
  split <;> first | exact weight_step .. | simp

theorem potential_add (w : View) (b k u v : ℕ) :
    potential w b k (u+v) = potential w b k u + potential (w.suffix u) b k v := by
  have q (t : ℕ) : (w.suffix u).q t = w.q (u+t) := by
    simp only [View.q, View.suffix, run_add]
  simp only [potential, sum_range_add, charge, forward, behind, suffix_front, q, Nat.add_assoc]

theorem bill_add (w : View) (b k u v : ℕ) :
    bill w b k (u+v) = bill w b k u + bill (w.suffix u) b k v := by
  unfold bill
  rw [potential_add, potential_add]
  ring

theorem shallow (w : View) (n : ℕ) (growth : w.ceiling < w.H n) (t : ℕ) (ht : t < n) :
    behind w t < n := by
  obtain ⟨i,hi,hni,eq⟩ := front_attained w 0 n (Nat.zero_le n) growth
  have h : w.H t ≤ w.H n := front_mono w.axis w.start w.ceiling ht.le
  unfold behind
  rcases le_total t i with hti|hit
  · have lip := (position_lipschitz w t i hti).2
    by_cases h0 : t = 0
    · subst t
      have : w.H 0 = w.ceiling := rfl
      omega
    omega
  · have := (position_lipschitz w i t hit).1
    omega

noncomputable def allowance (b j : ℕ) : ℝ := ((b:ℝ)+1) + overhead b j

theorem allowance_nonneg (b j : ℕ) : 0 ≤ allowance b j := by
  unfold allowance overhead
  positivity

theorem full_block (w : View) (b j k : ℕ) (hk : k ≤ 2^j)
    (fresh : ¬ Collision w (horizon b k)) :
    ((b:ℝ)+1)*k*gain w (horizon b k) ≤
      allowance b j * horizon b k + 2*bill w b k (horizon b k) := by
  rcases lt_or_ge w.ceiling (w.H (horizon b k)) with growth|flat
  · have est : potential w b (k+1) (horizon b k) = potential w b k (horizon b k) := by
      apply sum_congr rfl
      intro t ht
      unfold charge
      rw [stable _ _ _ (shallow w _ growth t (mem_range.mp ht))]
    unfold bill allowance
    rw [est]
    linarith only [local_bound w b j k (horizon b k) hk le_rfl fresh]
  · have le : gain w (horizon b k) ≤ 0 := by
      unfold gain
      exact_mod_cast sub_nonpos.mpr flat
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) le).trans
      (add_nonneg (mul_nonneg (allowance_nonneg ..) (by positivity))
        (mul_nonneg (by norm_num) (bill_nonneg ..)))

theorem all_blocks (w : View) (b j k n : ℕ) (hk : k ≤ 2^j)
    (fresh : ¬ Collision w n) :
    ((b:ℝ)+1)*k*gain w n ≤ allowance b j*n + 2*bill w b k n + ((b:ℝ)+1)*k*horizon b k := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hn : n < horizon b k
    · have h := (gain_le w n).trans (Nat.cast_le (α:=ℝ) |>.mpr hn.le)
      exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (b+1)*k)).trans
        (le_add_of_nonneg_left (add_nonneg (mul_nonneg (allowance_nonneg ..) (by positivity))
          (mul_nonneg (by norm_num) (bill_nonneg ..))))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have h := ih m (by have := horizon_pos b k; omega) (w.suffix (horizon b k))
      (fun hit => fresh hit.shift)
    rw [gain_add, bill_add, Nat.cast_add]
    linarith only [h, full_block w b j k hk (fun hit => fresh (hit.mono (by omega)))]

end Langton.Ingress
