import Langton.IngressCode
import Langton.IngressView
/-! A dyadic charging argument for the lengths of the observed cut records.
For each scale, an interval between entrances either stays near the cut or
pays for its length with a visit far behind the frontier. -/
namespace Langton.Ingress
open Finset

def behind (w : View) (t : ℕ) : ℤ := w.H t - w.q t

def forward (w : View) (t : ℕ) := w.q (t+1) = w.q t + 1
instance (w : View) (t : ℕ) : Decidable (forward w t) := by unfold forward; infer_instance

noncomputable def fee (w : View) (c : ℤ) (j i t : ℕ) : ℝ :=
  (if w.q t - (2:ℤ)^i ≤ c ∧ c ≤ w.q t + (2:ℤ)^i then 1 else 0) /
    ((2:ℝ)^j * 2^i) +
  (if forward w t ∧ (2:ℤ)^i ≤ behind w t then
    (if c = w.q t then 1 else 0) + (if c = w.q t + (2:ℤ)^i then 1 else 0)
   else 0)

noncomputable def cost (b : ℕ) (w : View) (c : ℤ) (j k t : ℕ) : ℝ :=
  (if c = w.q t then (j:ℝ)+3*((b:ℝ)+1) else 0) + ∑ i ∈ range k, fee w c j i t

theorem fee_nonneg (w : View) (c : ℤ) (j i t : ℕ) : 0 ≤ fee w c j i t := by
  unfold fee
  positivity

theorem cost_nonneg (b : ℕ) (w : View) (c : ℤ) (j k t : ℕ) : 0 ≤ cost b w c j k t := by
  unfold cost
  exact add_nonneg (by split <;> positivity)
    (sum_nonneg fun _ _ => fee_nonneg ..)

variable {w : View} {c : ℤ} {p t : ℕ}

theorem pay_gap (start : w.q p = c) (stop : w.q t = c) (ft : forward w t) (pt : p < t) (j i : ℕ) :
    (if 2^j * 2^i ≤ t-p then (1:ℝ) else 0) ≤
      ∑ u ∈ Ico (p+1) (t+1), fee w c j i u := by
  have nonneg := fun u (_ : u ∈ Ico (p+1) (t+1)) => fee_nonneg w c j i u
  split
  case isFalse => exact sum_nonneg nonneg
  case isTrue long =>
    let r := (2:ℤ)^i
    have hr : 0 < r := by dsimp [r]; positivity
    have pay (u : ℕ) (hu : u ∈ Ico (p+1) (t+1)) (fu : forward w u) (deep : r ≤ behind w u)
        (atCut : c = w.q u ∨ c = w.q u + r) :
        (1:ℝ) ≤ ∑ v ∈ Ico (p+1) (t+1), fee w c j i v := by
      apply le_trans _ (single_le_sum nonneg hu)
      unfold fee
      dsimp [r] at *
      rw [if_pos (And.intro fu deep)]
      apply le_add_of_nonneg_of_le (by positivity)
      rcases atCut with e|e <;> rw [if_pos e] <;> split <;> norm_num
    by_cases deep : r ≤ behind w t
    · exact pay t (mem_Ico.mpr ⟨pt, by omega⟩) ft deep (.inl stop.symm)
    have near (u : ℕ) (hu : u ∈ Ico (p+1) (t+1)) :
        w.q u - r ≤ c ∨ r ≤ behind w t := by
      obtain ⟨_,hu⟩ := mem_Ico.mp hu
      have hm : w.H u ≤ w.H t := front_mono _ _ _ (show u ≤ t by omega)
      have hq : w.q u ≤ w.H u := head_le_front w.admissible _
      unfold behind
      omega
    by_cases low : ∃ u ∈ Ico (p+1) (t+1), w.q u ≤ c-r
    · obtain ⟨u, hu, du⟩ := low
      obtain ⟨pu,ut⟩ := mem_Ico.mp hu
      have ex : ∃ v, u ≤ v ∧ v < t ∧ Entry w.axis w.start (c-r) v := by
        by_contra! none
        have back : w.q t ≤ c-r := stays_back (a:=w.axis) (s:=w.start) du
          (show u ≤ t by omega) none
        omega
      obtain ⟨v, uv, vt, ev⟩ := ex
      have qv : w.q v = c-r := ev.1
      have hp : w.q p ≤ w.H p := head_le_front w.admissible _
      have hv : w.H p ≤ w.H v := front_mono _ _ _ (show p ≤ v by omega)
      have fv : forward w v := by unfold forward; rw [qv]; exact ev.2
      exact pay v (mem_Ico.mpr ⟨by omega,by omega⟩) fv (by unfold behind; omega)
        (.inr (by omega))
    push_neg at low
    have len : (2:ℝ)^j * 2^i ≤ ((Ico (p+1) (t+1)).card : ℝ) := by
      rw [Nat.card_Ico, Nat.add_sub_add_right]
      exact_mod_cast long
    calc
      (1:ℝ) ≤ ∑ _u ∈ Ico (p+1) (t+1), 1 / ((2:ℝ)^j * 2^i) := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
        exact len
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        have h : w.q u - r ≤ c ∧ c ≤ w.q u + r := ⟨(near u hu).resolve_right deep,
          by have := low u hu; omega⟩
        unfold fee
        rw [if_pos h]
        exact le_add_of_nonneg_right (by positivity)

theorem displacement_bound (a : Dir) (s : State) (h : p ≤ t) :
    (project a ((run s t).pos - (run s p).pos)).natAbs ≤ t-p := by
  rw [map_sub]
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t _ ih => have := project_step a s t; omega

theorem charge_coord (b : ℕ) (z : ℤ) (start : w.q p = c) (stop : w.q t = c)
    (ft : forward w t) (pt : p < t) (j k : ℕ) (bound : t-p ≤ 2^k) (hz : z.natAbs ≤ t-p) :
    ((b:ℝ)+1) * (chunks b z.natAbs).length ≤ (j:ℝ)+(b+1) +
    ∑ i ∈ range k, ∑ u ∈ Ico (p+1) (t+1), fee w c j i u := by
  have h := digits_charge b (j:=j) bound hz
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh
  exact hh.trans (add_le_add le_rfl (sum_le_sum (fun i _ => pay_gap start stop ft pt j i)))

theorem charge_step (b : ℕ) (start : w.q p = c) (stop : w.q t = c)
    (ft : forward w t) (pt : p < t) (j k : ℕ) (bound : t-p ≤ 2^k) (l : List Point) :
    ((b:ℝ)+1) * ((encode b (((run w.start t).pos - (run w.start p).pos) :: l)).length : ℝ) ≤
    ((b:ℝ)+1) * (encode b l).length + ∑ u ∈ Ico (p+1) (t+1), cost b w c j k u := by
  let z := (run w.start t).pos - (run w.start p).pos
  have xcost := charge_coord b _ start stop ft pt j k bound
    (displacement_bound .east w.start pt.le)
  have ycost := charge_coord b _ start stop ft pt j k bound
    (displacement_bound .north w.start pt.le)
  let f (u : ℕ) : ℝ := if c = w.q u then (j:ℝ)+3*((b:ℝ)+1) else 0
  have fixed : (j:ℝ)+3*((b:ℝ)+1) ≤ ∑ u ∈ Ico (p+1) (t+1), f u := by
    have h : t ∈ Ico (p+1) (t+1) := mem_Ico.mpr ⟨pt,by omega⟩
    have := single_le_sum (f:=f) (fun _ _ => by unfold f; split <;> positivity) h
    simpa only [f, if_pos stop.symm] using this
  change ((b:ℝ)+1) * ((chunks b z.1.natAbs).length : ℝ) ≤ _ at xcost
  change ((b:ℝ)+1) * ((chunks b z.2.natAbs).length : ℝ) ≤ _ at ycost
  have axis : project w.axis z = 0 := by
    unfold z
    rw [map_sub]
    exact sub_eq_zero.mpr (stop.trans start.symm)
  have zero : z.1 = 0 ∨ z.2 = 0 := by
    cases h : w.axis <;> rw [h] at axis <;> simp [project] at axis <;> simp [axis]
  change ((b:ℝ)+1) * ((encode b (z :: l)).length : ℝ) ≤ _
  simp only [encode, put_length, cost, sum_add_distrib]
  push_cast
  rw [sum_comm (s:=Ico (p+1) (t+1)) (t:=range k)]
  unfold f at fixed
  have emp : (chunks b 0).length = 0 := by simp [chunks]
  rcases zero with x|y
  · rw [x, Int.natAbs_zero, emp, Nat.cast_zero]
    linarith only [fixed, ycost]
  · rw [y, Int.natAbs_zero, emp, Nat.cast_zero]
    linarith only [fixed, xcost]

theorem charge_cut (b : ℕ) (w : View) (c : ℤ) (j k n : ℕ) (hn : n ≤ 2^k) :
    ((b:ℝ)+1) * ((encode b (gaps (visits w.axis w.start c n))).length : ℝ) ≤
      ∑ t ∈ range n, cost b w c j k t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases first : ∃ t < n, Entry w.axis w.start c t
    · obtain ⟨t, tn, et, _, eq⟩ := last_entry first
      rw [eq]
      by_cases prev : ∃ p < t, Entry w.axis w.start c p
      · obtain ⟨p, pt, ep, _, eqp⟩ := last_entry prev
        have hist := ih (p+1) (by omega) (by omega)
        rw [visits, if_pos ep] at hist
        rw [eqp, gaps]
        have ft : forward w t := by unfold forward; rw [show w.q t = c from et.1]; exact et.2
        apply (charge_step b (w:=w) ep.1 et.1 ft pt j k (by omega) _).trans
        apply (add_le_add hist le_rfl).trans
        rw [sum_range_add_sum_Ico _ (by omega)]
        exact sum_le_sum_of_subset_of_nonneg (range_mono tn) (fun _ _ _ => cost_nonneg ..)
      · push_neg at prev
        rw [no_entry prev, gaps, encode, List.length_nil, Nat.cast_zero, mul_zero]
        exact sum_nonneg (fun _ _ => cost_nonneg ..)
    · push_neg at first
      rw [no_entry first, gaps, encode, List.length_nil, Nat.cast_zero, mul_zero]
      exact sum_nonneg (fun _ _ => cost_nonneg ..)

end Langton.Ingress
