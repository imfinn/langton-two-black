import Langton.IngressPassage

/-! A finite bound on the least translating period at any prescribed
positive signed speed. The length of the initial transient is unrestricted. -/
namespace Langton.Ingress
open Real

theorem period_shift {s : State} {P : ℕ} {v : Point} (h : TranslatesFrom s P v)
    (k j : ℕ) :
    (run s (k*P+j)).pos = (run s j).pos + k • v ∧
    (run s (k*P+j)).dir = (run s j).dir ∧ read s (k*P+j) = read s j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*P) P, Nat.add_assoc]
    obtain ⟨pos,dir,r⟩ := h.2.2 (k*P+j)
    rw [pos,dir,r,ih.1,ih.2.1,ih.2.2,succ_nsmul,add_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem transfer {s : State} {P Q i : ℕ} {v u : Point} (h : TranslatesFrom s P v)
    (g : TranslatesFrom (run s i) Q u) : TranslatesFrom s Q u := by
  refine ⟨g.1,g.2.1,fun j => ?_⟩
  have pos := h.1
  have ge : i ≤ i*P := by simpa using Nat.mul_le_mul_left i pos
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ge
  have f := g.2.2 (t+j)
  unfold read at f ⊢
  simp only [← run_add, show i+(Q+(t+j)) = i*P+(Q+j) by omega,
    show i+(t+j) = i*P+j by omega] at f
  have a := period_shift h i (Q+j)
  have b := period_shift h i j
  unfold read at a b
  rw [a.2.2,b.2.2,a.1,b.1,a.2.1,b.2.1] at f
  refine ⟨?_,f.2⟩
  apply add_right_cancel (b:=i • v)
  rw [f.1]
  abel

theorem fast_block (w : View) (q R : ℕ) (big : cutoff 20 ≤ R)
    (price : (q:ℝ) < 2*log (log R) - 4*log (log (log R)) - 48)
    (progress : w.ceiling + R ≤ w.H (q*R)) :
    ∃ i Q : ℕ, ∃ u : Point, Q ≤ q*R ∧ 0 < project w.axis u ∧
      TranslatesFrom (run w.start i) Q u := by
  have rpos : 0 < R := by have := cutoff_ge 20; omega
  obtain ⟨m,_,hm,top⟩ := front_attained w 0 (q*R) (Nat.zero_le _)
    (show w.ceiling < w.H (q*R) by omega)
  have start : x w.axis w.start 0 ≤ w.ceiling := w.admissible.1
  have high : w.ceiling < x w.axis w.start m := by change w.ceiling < w.q m; omega
  have ex := exists_entry start high
  let k := Nat.find ex
  obtain ⟨km,entry⟩ := Nat.find_spec ex
  change k < m at km
  have first : w.H k = w.ceiling := by
    apply le_antisymm _ (front_mono w.axis w.start w.ceiling (Nat.zero_le k))
    by_contra! gt
    obtain ⟨j,_,jk,jq⟩ := front_attained w 0 k (Nat.zero_le _) gt
    have back : w.q j ≤ w.ceiling := stays_back start (Nat.zero_le j)
      fun i _ ij ei => Nat.find_min ex (show i < k by omega) ⟨by omega,ei⟩
    exact (not_lt_of_ge (show w.H k ≤ w.ceiling by rwa [← jq])) gt
  have head : w.q k = w.ceiling := entry.1
  have fresh : Admissible w.axis (run w.start k) (project w.axis (run w.start k).pos) := by
    change Admissible w.axis (run w.start k) (w.q k)
    rw [head, ← first]
    exact (w.suffix k).admissible
  have reach : (R:ℤ) ≤ project w.axis (relPos (run w.start k) (m-k)) := by
    rw [relPos, map_sub, ← run_add, Nat.add_sub_of_le km.le]
    change (R:ℤ) ≤ w.q m - w.q k
    omega
  have fast : ((m-k:ℕ):ℝ) < (2*log (log R) - 4*log (log (log R)) - 48)*R := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right price (by positivity : (0:ℝ) < R))
    exact_mod_cast (by omega : m-k ≤ q*R)
  obtain ⟨i,Q,u,len,dir,h⟩ := fast_passage_translates _ _ R (m-k) fresh reach big fast
  exact ⟨k+i,Q,u,by omega,dir,by rw [run_add]; exact h⟩

theorem speed_period {s : State} {P : ℕ} {v : Point} (h : TranslatesFrom s P v)
    (d : Dir) (F : ℤ) (adm : Admissible d s F) (q R : ℕ)
    (speed : (P:ℤ) ≤ q * project d v) (big : cutoff 20 ≤ R)
    (price : (q:ℝ) < 2*log (log R) - 4*log (log (log R)) - 48) :
    ∃ Q : ℕ, ∃ u : Point, Q ≤ q*R ∧ 0 < project d u ∧ TranslatesFrom s Q u := by
  let w : View := ⟨d,s,F,adm⟩
  by_contra none
  have slow (n : ℕ) : w.H (n+q*R) < w.H n + R := by
    by_contra! high
    rw [← suffix_front] at high
    obtain ⟨i,Q,u,le,dir,rep⟩ := fast_block (w.suffix n) q R big price high
    have h' : TranslatesFrom (run s (n+i)) Q u := by rw [run_add]; exact rep
    exact none ⟨Q,u,le,dir,transfer h h'⟩
  have bound (n : ℕ) : w.H (n*(q*R)) ≤ F + (n:ℤ)*((R:ℤ)-1) := by
    induction n with
    | zero => simp [View.H,front,w]
    | succ n ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      have := slow (n*(q*R))
      omega
  let k := (F - project d s.pos).toNat + 1
  have lost : F - project d s.pos < (k:ℤ)*P := by
    have ge : k ≤ k*P := by simpa using Nat.mul_le_mul_left k h.1
    have hk : F - project d s.pos < (k:ℤ) := by dsimp [k]; omega
    exact hk.trans_le (by exact_mod_cast ge)
  have obs := bound (k*P)
  have le : project d (run s ((k*P)*(q*R))).pos ≤ w.H ((k*P)*(q*R)) := head_le_front adm _
  have eq : (run s ((k*P)*(q*R))).pos = s.pos + (k*(q*R)) • v := by
    rw [show (k*P)*(q*R) = k*(q*R)*P by ring]
    simpa only [Nat.add_zero, run] using (period_shift h (k*(q*R)) 0).1
  rw [eq,map_add,map_nsmul,nsmul_eq_mul] at le
  push_cast at le obs
  have md := mul_le_mul_of_nonneg_left speed (by positivity : (0:ℤ) ≤ (k:ℤ)*R)
  linarith only [lost,obs,le,md]

theorem cutoff_mono : Monotone cutoff := by
  intro a b h
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul (show width a ≤ width b by unfold width; omega)
      (Nat.pow_le_pow_right (by decide) h))) _

theorem cutoff_price (q : ℕ) :
    let R := cutoff (2*q+128)
    (q:ℝ) < 2*log (log R) - 4*log (log (log R)) - 48 := by
  let j := 2*q+128
  let R := cutoff j
  let L := log (log R)
  have aux : log R = 2 * (((j:ℝ)+4)*2^j*log 2) := log_cutoff j
  have low : (2:ℝ)^j ≤ log R := by
    have c : 1 ≤ 2 * ((j:ℝ)+4) * log 2 := by
      nlinarith [log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) j]
    linarith only [aux, mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 2^j)]
  have lower : (q:ℝ)+64 ≤ L := by
    have h := log_le_log (by positivity) low
    rw [log_pow] at h
    have m := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) j)
    change (j:ℝ)*log 2 ≤ L at h
    have eq : (j:ℝ) = 2*q+128 := by unfold j; push_cast; rfl
    linarith only [h,m,eq]
  have lp : 0 < L := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  have h := log_le_sub_one_of_pos (show (0:ℝ) < L/2^2 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  push_cast at h
  change (q:ℝ) < 2*L - 4*log L - 48
  linarith only [h,log_two_lt_d9,lower]

end Langton.Ingress

namespace Langton
open Ingress

/-- At signed speed at least 1/q there exists a translating period
bounded solely in terms of q, valid at the original translating onset.
In particular this bounds the least such period. -/
theorem bounded_translating_period {s : State} {P : ℕ} {v : Point}
    (finite : FiniteInk s) (h : TranslatesFrom s P v) (d : Dir) (q : ℕ)
    (speed : (P:ℤ) ≤ q * project d v) :
    ∃ Q : ℕ, ∃ u : Point, Q ≤ q * cutoff (2*q+128) ∧
      0 < project d u ∧ TranslatesFrom s Q u := by
  obtain ⟨F,adm⟩ := finite_has_ceiling s finite d
  exact speed_period h d F adm q _ speed (cutoff_mono (by omega)) (cutoff_price q)

end Langton
