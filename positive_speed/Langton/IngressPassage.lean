import Langton.IngressEscape

/-! A finite statement with a visible witness and explicit lower-order
term. Only the open half-plane ahead of the head has to start white. -/
namespace Langton.Ingress
open Real

def cutoff (j : ℕ) : ℕ := horizon j (2^j) ^ 2

theorem cutoff_ge (j : ℕ) : j ≤ cutoff j :=
  (Nat.lt_two_pow_self (n:=j)).le.trans
    ((horizon_ge j _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

theorem select_cutoff (R : ℕ) (big : cutoff 20 ≤ R) :
    ∃ j ≥ 20, cutoff j ≤ R ∧ R < cutoff (j+1) := by
  have ex : ∃ k, R < cutoff (20+k) :=
    ⟨R, lt_of_lt_of_le (by omega : R < 20+R) (cutoff_ge _)⟩
  have h := Nat.find_spec ex
  generalize e : Nat.find ex = k at h
  cases k with
  | zero => simp only [Nat.add_zero] at h; omega
  | succ k =>
    have prev := Nat.find_min ex (show k < Nat.find ex by omega)
    exact ⟨20+k, by omega, le_of_not_gt prev, h⟩

theorem log_cutoff (j : ℕ) :
    log (cutoff j) = 2 * (((j:ℝ)+4) * 2^j * log 2) := by
  unfold cutoff horizon scales width
  push_cast
  rw [log_pow, log_pow]
  push_cast
  rfl

theorem log_range (j R : ℕ) (hj : 20 ≤ j) (lo : cutoff j ≤ R) (hi : R < cutoff (j+1)) :
    (j:ℝ)/2 ≤ log (log R) ∧
    log (log R) ≤ j * log 2 + 2 * log 2 + log ((j:ℝ)+5) := by
  have pos : (0:ℝ) < cutoff j := by exact_mod_cast (show 0 < cutoff j by
    have := cutoff_ge j; omega)
  have n : (1:ℝ) < R := by exact_mod_cast (show 1 < R by have := cutoff_ge j; omega)
  have a := log_le_log pos (Nat.cast_le (α:=ℝ) |>.mpr lo)
  have b := log_le_log (by linarith : (0:ℝ) < R) (Nat.cast_le (α:=ℝ) |>.mpr hi.le)
  rw [log_cutoff] at a b
  rw [Nat.cast_succ, pow_succ] at b
  constructor
  · have low : (2:ℝ)^j ≤ log R := by
      have c : 1 ≤ 2 * ((j:ℝ)+4) * log 2 := by
        nlinarith [log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) j]
      linarith only [a, mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 2^j)]
    have h := log_le_log (by positivity) low
    rw [log_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) j)]
  · have high : log R ≤ 2^j * (2:ℝ)^2 * ((j:ℝ)+5) := by
      have c := mul_le_of_le_one_right (show (0:ℝ) ≤ ((j:ℝ)+5)*2^j by positivity)
        (show log 2 ≤ 1 by linarith [log_two_lt_d9])
      linarith only [b,c]
    have h := log_le_log (log_pos n) high
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow] at h
    push_cast at h
    exact h

def lowIndex (j : ℕ) : ℕ := 10*(j+4)

theorem coefficient_gap (j R : ℕ) (hj : 20 ≤ j) (lo : cutoff j ≤ R)
    (hi : R < cutoff (j+1)) :
    ((j:ℝ)+6) * (log (log R) - 2*log (log (log R)) - 24) + 2*width j ≤
    ((j:ℝ)+1) * (log (↑((2:ℕ)^j)+1) - log (↑(lowIndex j)+1)) := by
  let L := log (log R)
  obtain ⟨low,high⟩ := log_range j R hj lo hi
  have j20 : (20:ℝ) ≤ j := by exact_mod_cast hj
  have plus : 1 ≤ L := by unfold L; linarith
  have pos : 0 < L := by linarith
  have h1 : log ((j:ℝ)+5) ≤ 2 + log L := by
    have h := log_le_log (by positivity : (0:ℝ) < j+5)
      (show (j:ℝ)+5 ≤ 2^2*L by unfold L; linarith)
    rw [log_mul (by positivity) (by positivity), log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have h2 : log (↑(lowIndex j)+1) ≤ 5 + log L := by
    have k : (lowIndex j:ℝ)+1 ≤ 2^5*L := by
      unfold lowIndex L
      push_cast
      linarith
    have h := log_le_log (by positivity) k
    rw [log_mul (by positivity) (by positivity), log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have h3 : (j:ℝ)*log 2 ≤ log (↑((2:ℕ)^j)+1) := by
    push_cast
    rw [← log_pow]
    exact log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)
  have h4 : L ≤ 2*((j:ℝ)+6) := by
    have h := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) j)
      (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    unfold L
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < j+5), log_two_lt_d9]
  have gap : L - 2*log L - 9 ≤ log (↑((2:ℕ)^j)+1) - log (↑(lowIndex j)+1) := by
    change L ≤ _ at high
    linarith only [high, h1,h2,h3,log_two_lt_d9]
  unfold width
  simp only [Nat.cast_add, Nat.cast_ofNat]
  have mul := mul_le_mul_of_nonneg_left gap (by positivity : (0:ℝ) ≤ j+1)
  unfold L at *
  linarith only [mul, h4, log_nonneg plus, j20]

theorem passage (w : View) (R T : ℕ) (start : w.ceiling = w.q 0)
    (reach : (R:ℤ) ≤ w.q T - w.q 0) (big : cutoff 20 ≤ R) :
    Collision w T ∨
      (2 * log (log R) - 4 * log (log (log R)) - 48) * R ≤ T := by
  by_cases hit : Collision w T
  · exact Or.inl hit
  right
  obtain ⟨j,hj,lo,hi⟩ := select_cutoff R big
  have hs : w.q T - w.q 0 ≤ (T:ℤ) := by
    simpa using (position_lipschitz w 0 T (Nat.zero_le T)).2
  have rt : R ≤ T := by omega
  have large : allowance j j + ((j:ℝ)+1) ≤ lowIndex j := by
    unfold allowance overhead lowIndex width
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have uv : lowIndex j ≤ 2^j := by
    refine le_trans ?_ (sq_pow j (by omega))
    unfold lowIndex
    nlinarith only [hj, Nat.mul_le_mul_right j hj]
  have ent := entropy w j j (lowIndex j) (2^j) T T (by unfold lowIndex; omega)
    uv le_rfl le_rfl hit (lo.trans rt) large
  have hq : (w.q T:ℝ) - w.q 0 ≤ gain w T := by
    have ht : (w.q T:ℝ) ≤ w.H T := by exact_mod_cast head_le_front w.admissible T
    unfold gain
    rw [start, Int.cast_sub]
    linarith only [ht]
  have rg : (R:ℝ) ≤ gain w T := (show (R:ℝ) ≤ (w.q T:ℝ) - w.q 0 by exact_mod_cast reach).trans hq
  have eps := entries_bound w T
  have one : (1:ℝ) ≤ gain w T := le_trans (by exact_mod_cast
    (show 1 ≤ R by have := cutoff_ge j; omega)) rg
  have est : 4 * entries w T ≤ T + 4*gain w T := by linarith only [eps,hq,one]
  have count := mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (α:=ℝ) (width j))
  have gap := mul_le_mul_of_nonneg_right (coefficient_gap j R hj lo hi) (gain_nonneg w T)
  unfold width at ent gap count
  simp only [Nat.cast_add, Nat.cast_ofNat] at ent gap count
  have result : (2 * log (log R) - 4 * log (log (log R)) - 48) * gain w T ≤ T := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < j+6)
    linarith only [ent,gap,count]
  rcases le_total (2 * log (log R) - 4 * log (log (log R)) - 48) 0 with neg|pos
  · exact (mul_nonpos_of_nonpos_of_nonneg neg (by positivity : (0:ℝ) ≤ R)).trans (by positivity)
  · exact (mul_le_mul_of_nonneg_left rg pos).trans result

end Langton.Ingress

namespace Langton
open Real Ingress

/-- A sufficiently fast passage already contains one complete period
of an actual permanent translation with strictly positive forward drift. -/
theorem fast_passage_translates (s : State) (d : Dir) (R T : ℕ)
    (white : Admissible d s (project d s.pos))
    (reach : (R:ℤ) ≤ project d (relPos s T)) (big : cutoff 20 ≤ R)
    (fast : (T:ℝ) < (2*log (log R) - 4*log (log (log R)) - 48)*R) :
    ∃ i P : ℕ, ∃ v : Point, i+P ≤ T ∧ 0 < project d v ∧ TranslatesFrom (run s i) P v := by
  let w : View := ⟨d,s,project d s.pos,white⟩
  rw [relPos, map_sub] at reach
  exact ((passage w R T rfl reach big).resolve_right (not_le.mpr fast)).forces

end Langton
