import Langton.IngressCost

/-! Summing the cost of distinct cut histories over space and time. -/
namespace Langton.Ingress
open Finset

noncomputable def weight (d : ℤ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, if (2:ℤ)^i ≤ d then (1:ℝ) else 0

theorem fee_sum (S : Finset ℤ) (w : View) (j i t : ℕ) :
    ∑ c ∈ S, fee w c j i t ≤ 3/(2:ℝ)^j +
      2 * (if forward w t ∧ (2:ℤ)^i ≤ behind w t then (1:ℝ) else 0) := by
  unfold fee
  rw [sum_add_distrib, ← sum_div, sum_boole]
  apply add_le_add
  · let r := (2:ℤ)^i
    have hr : 0 < r := by unfold r; positivity
    have sub : S.filter (fun c => w.q t - r ≤ c ∧ c ≤ w.q t + r) ⊆
        Icc (w.q t-r) (w.q t+r) :=
      fun c hc => mem_Icc.mpr (mem_filter.mp hc).2
    have bd := card_le_card sub
    rw [Int.card_Icc] at bd
    have card : ((S.filter (fun c => w.q t - r ≤ c ∧ c ≤ w.q t + r)).card : ℤ) ≤ 3*r := by
      omega
    have h : ((S.filter (fun c => w.q t - r ≤ c ∧ c ≤ w.q t + r)).card : ℝ) ≤
        3*(2:ℝ)^i := by
      have h' := (Int.cast_le (R:=ℝ)).mpr card
      push_cast [r] at h'
      exact h'
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^j * 2^i)).trans
      (by
        apply le_of_eq
        field_simp
        ring)
  · have single (x : ℤ) : (∑ c ∈ S, if c = x then (1:ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq' S x (fun _ => (1:ℝ))]
      split <;> norm_num
    by_cases h : forward w t ∧ (2:ℤ)^i ≤ behind w t
    · simp only [if_pos h, sum_add_distrib, mul_one]
      linarith only [single (w.q t), single (w.q t + 2^i)]
    · simp [h]

noncomputable def overhead (b j : ℕ) : ℝ := (j:ℝ)+3*((b:ℝ)+1)+3*width b

noncomputable def charge (w : View) (t k : ℕ) : ℝ :=
  if forward w t then weight (behind w t) k else 0

theorem cost_sum (S : Finset ℤ) (w : View) (b j k t : ℕ) (hk : k ≤ 2^j) :
    ∑ c ∈ S, cost b w c j (scales b k) t ≤ overhead b j + 2*charge w t (scales b k) := by
  unfold cost
  rw [sum_add_distrib, sum_comm]
  have first : (∑ c ∈ S, if c = w.q t then (j:ℝ)+3*((b:ℝ)+1) else 0) ≤
      (j:ℝ)+3*((b:ℝ)+1) := by
    rw [sum_ite_eq' S (w.q t) (fun _ => (j:ℝ)+3*((b:ℝ)+1))]
    split <;> first | exact le_rfl | positivity
  have h := sum_le_sum (s:=range (scales b k)) (fun i _ => fee_sum S w j i t)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum] at h
  have eq : (scales b k:ℝ) * (3 / 2^j) ≤ 3*width b := by
    unfold scales
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have k' : (k:ℝ) ≤ 2^j := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left k' (Nat.cast_nonneg (α:=ℝ) (width b))]
  unfold charge weight overhead
  by_cases hf : forward w t
  · simp only [hf, true_and, if_true] at h ⊢
    linarith only [h, first, eq]
  · simp [hf] at h first ⊢
    linarith only [h, first, eq]

noncomputable def potential (w : View) (b k n : ℕ) : ℝ :=
  ∑ t ∈ range n, charge w t (scales b k)

theorem local_bound (w : View) (b j k n : ℕ) (hk : k ≤ 2^j) (hn : n ≤ horizon b k)
    (fresh : ¬ Collision w n) :
    ((b:ℝ)+1) * k * gain w n ≤ ((b:ℝ)+1)*horizon b k + overhead b j*n + 2*potential w b k n := by
  have upper : w.ceiling ≤ w.H n := front_mono w.axis w.start w.ceiling (Nat.zero_le n)
  obtain ⟨m, hm, top⟩ : ∃ m ≤ n, ∀ c : ℤ, w.ceiling ≤ c → c < w.H n → c < w.q m := by
    rcases upper.eq_or_lt with e | lt
    · exact ⟨0, Nat.zero_le n, fun c _ _ => by omega⟩
    · obtain ⟨m, _, hm, eq⟩ := front_attained w 0 n (Nat.zero_le n) lt
      exact ⟨m, hm, fun c _ h => h.trans_eq eq.symm⟩
  let S := Icc w.ceiling (w.H n - 1)
  let f := fun c => gaps (visits w.axis w.start c m)
  have no_match (c d : ℤ) (hc : c ∈ S) (hd : d ∈ S) (cd : c < d) (he : f c = f d) :
      False := by
    have lo := (mem_Icc.mp hc).1
    have hi := mem_Icc.mp hd
    apply fresh
    exact ⟨0,m,c,d,by omega,lo,cd,by rw [zero_add]; exact top d hi.1 (by omega),he⟩
  have inj : Set.InjOn f S := by
    intro c hc d hd he
    rcases lt_trichotomy c d with lt|eq|gt
    · exact (no_match c d hc hd lt he).elim
    · exact eq
    · exact (no_match d c hd hc gt he.symm).elim
  have card : (S.card:ℝ) = gain w n := by
    unfold S gain
    rw [Int.card_Icc, sub_add_cancel, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have h := (Nat.cast_le (α:=ℝ)).mpr (counting inj b k)
  rw [Nat.cast_mul, card, Nat.cast_add, Nat.cast_sum] at h
  have bound := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ b+1)
  rw [← mul_assoc, mul_add, mul_sum] at bound
  refine bound.trans ?_
  rw [add_assoc]
  apply add_le_add_left
  calc
    _ ≤ ∑ c ∈ S, ∑ t ∈ range n, cost b w c j (scales b k) t := by
      apply sum_le_sum
      intro c _
      exact (charge_cut b w c j (scales b k) m (hm.trans hn)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => cost_nonneg ..))
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum (fun t _ => cost_sum S w b j k t hk)).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum, mul_comm (n:ℝ)]
      exact le_rfl

end Langton.Ingress
