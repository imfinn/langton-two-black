import Langton.IngressLimit
import Langton.Escape

/-! The maximum escape distance of a nontranslating ant. The threshold
depends on the initial extent of the ink, measured from the head, and on
the desired precision. The same bound applies at every earlier time. -/
namespace Langton
open Real Filter
namespace Ingress

theorem band_bound (w : View) (a l m N : ℕ) (ha : 2 ≤ a) (hl : 20*(a+4) ≤ l)
    (lo : threshold a l ≤ N) (hi : N < threshold a (l+1)) (hm : m ≤ N)
    (fresh : ¬ Collision w m) (initial : w.ceiling - w.q 0 ≤ (l:ℤ)) (pos : w.q 0 ≤ w.q m) :
    ((a:ℝ)-1)*log (log N)*((w.q m:ℝ)-w.q 0) ≤ (((a:ℝ)-1)/2+6)*N := by
  have size := band_ge a l ha
  have time : band a l ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans lo
  have pN : 1 < N := by omega
  have hl' : l ≤ a*l := by nlinarith
  have bound := entropy w a (a*l) (2^l) (2^(a*l)) m N (by positivity)
    (Nat.pow_le_pow_right (by decide) hl') le_rfl hm fresh lo (enough_scales a l hl)
  have gain_cost : coefficient a l * gain w m ≤ 2*width a*entries w m + N := by
    refine le_trans (mul_le_mul_of_nonneg_right (coefficient_bound a l) (gain_nonneg w m)) ?_
    linarith only [bound]
  have hd : (w.ceiling:ℝ) - w.q 0 ≤ band a l := by
    exact_mod_cast initial.trans (Int.ofNat_le.mpr size)
  have overhead_cost : coefficient a l * ((w.ceiling:ℝ) - w.q 0) ≤ N := by
    have square : (band a l:ℝ) ^ 2 ≤ N := by exact_mod_cast lo
    rw [sq] at square
    exact (mul_le_mul_of_nonneg_left hd (coefficient_nonneg a l ha hl)).trans
      ((mul_le_mul_of_nonneg_right (coefficient_small a l) (by positivity)).trans square)
  have top : (w.q m:ℝ) - w.q 0 ≤ gain w m + ((w.ceiling:ℝ) - w.q 0) := by
    have h : (w.q m:ℝ) ≤ w.H m := by exact_mod_cast (head_le_front w.admissible m)
    unfold gain
    push_cast
    linarith only [h]
  have nonneg : 0 ≤ (w.q m:ℝ) - w.q 0 := sub_nonneg.mpr (by exact_mod_cast pos)
  have lower := mul_le_mul_of_nonneg_right (coefficient_large a l N ha hl hi pN) nonneg
  have upper := mul_le_mul_of_nonneg_left top (coefficient_nonneg a l ha hl)
  have rate := mul_le_mul_of_nonneg_left (entries_bound w m) (Nat.cast_nonneg (α:=ℝ) (width a))
  have mn := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hm)
    (Nat.cast_nonneg (α:=ℝ) (width a))
  have hwidth : (width a:ℝ) ≤ N := by exact_mod_cast (by unfold width; omega : width a ≤ N)
  unfold width at rate mn lower gain_cost hwidth
  push_cast at rate mn lower gain_cost hwidth
  linarith only [lower,upper,gain_cost,overhead_cost,rate,mn,hwidth,Nat.cast_nonneg (α:=ℝ) N]

/-- A single explicit (very large) threshold for every board contained
in the prescribed square about its initial head. -/
theorem escape_bound (c : State) (B a N : ℕ)
    (ink : ∀ d, Admissible d c (project d c.pos + B))
    (slow : ¬ EventuallyTranslating c) (ha : 2 ≤ a)
    (hN : threshold a (max B (20*(a+4))) ≤ N) (m : ℕ) (hm : m ≤ N) :
    ((a:ℝ)-1)*log (log N)*(escapeRadius c m:ℝ) ≤ (((a:ℝ)-1)/2+6)*N := by
  obtain ⟨l, hl, lo, hi⟩ := choose_band _ _ _ ha hN
  obtain ⟨d, hd⟩ := exists_project_relPos_eq_escapeRadius c m
  let w : View := ⟨d,c,project d c.pos+B,ink d⟩
  unfold relPos at hd
  rw [map_sub] at hd
  change w.q m - w.q 0 = (escapeRadius c m:ℤ) at hd
  have offset : w.ceiling = w.q 0 + B := rfl
  have fresh : ¬ Collision w m := by
    intro hit
    obtain ⟨i,P,v,_,_,h⟩ := hit.forces
    exact slow ⟨i,P,v,h⟩
  have h := band_bound w a l m N ha (by omega) lo hi hm fresh (by omega) (by omega)
  rw [← Int.cast_sub, hd, Int.cast_natCast] at h
  exact h

theorem finite_extent (c : State) (finite : FiniteInk c) :
    ∃ B : ℕ, ∀ d, Admissible d c (project d c.pos + B) := by
  choose F hF using finite_has_ceiling c finite
  let offsets := fun d => (F d - project d c.pos).toNat
  let B := Finset.univ.sup offsets
  refine ⟨B, fun d => ?_⟩
  have h : (F d - project d c.pos).toNat ≤ B := Finset.le_sup (f:=offsets) (Finset.mem_univ d)
  have h' : F d ≤ project d c.pos + B := by omega
  exact ⟨(hF d).1.trans h', fun z hz => ((hF d).2 z hz).trans h'⟩

end Ingress

/-- Uniformly over all times m ≤ N, the largest excursion is at most
(1/2 + o(1)) N / log log N. Logarithms are natural. -/
theorem nontranslating_escape (c : State) (finite : FiniteInk c)
    (slow : ¬ EventuallyTranslating c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N,
      (escapeRadius c m:ℝ) * log (log N) ≤ (1/2+ε)*N := by
  obtain ⟨B, ink⟩ := Ingress.finite_extent c finite
  obtain ⟨k, hk⟩ := exists_nat_ge (6/ε)
  let a := k+2
  have ha : 2 ≤ a := by unfold a; omega
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have more : (k:ℝ) ≤ (a:ℝ)-1 := by unfold a; push_cast; linarith
  have six := (div_le_iff₀ hε).mp (hk.trans more)
  filter_upwards [eventually_ge_atTop (Ingress.threshold a (max B (20*(a+4))))] with N hN
  intro m hm
  have bound := Ingress.escape_bound c B a N ink slow ha hN m hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (a:ℝ)-1 by linarith)
  linarith only [bound, mul_le_mul_of_nonneg_right six (Nat.cast_nonneg (α:=ℝ) N)]

/-- Even arbitrarily late excursions just above the log-log threshold
force eventual nonzero translation. -/
theorem fast_excursions_translate (c : State) (finite : FiniteInk c)
    (ε : ℝ) (hε : 0 < ε)
    (fast : ∃ᶠ N : ℕ in atTop, ∃ m ≤ N,
      (1/2+ε)*N < (escapeRadius c m:ℝ) * log (log N)) :
    EventuallyTranslating c := by
  by_contra slow
  obtain ⟨N, ⟨m, hm, h⟩, bound⟩ := (fast.and_eventually
    (nontranslating_escape c finite slow ε hε)).exists
  exact (not_le.mpr h) (bound m hm)

end Langton
