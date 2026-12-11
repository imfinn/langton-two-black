import Langton.DiagonalBack
import Langton.DiagonalSum

/-!
# A clock on finite histories
The head correction is chosen backwards from the end of the run.
The flip term cancels in pairs at each cell. Only the two endpoint
corrections and at most one flip per cell remain in the final estimate.
-/
namespace Langton.Diagonal.Table
open Finset

variable {d : Table} {a b : ℤ} (h : d.Valid)

include h
theorem constants : 0 < d.den ∧ 3*d.den ≤ 2*d.num ∧ 0 ≤ d.amp ∧ 0 ≤ d.bound := by
  have hdr := h.1
  simp only [header, Bool.and_eq_true, decide_eq_true_eq] at hdr
  exact ⟨hdr.1.1.1,hdr.1.1.2.1,hdr.1.1.2.2.1,hdr.1.1.2.2.2.1⟩

theorem rate_ge : 3/2 ≤ d.rate := by
  obtain ⟨hd,hn,_,_⟩ := constants h
  have hd' : 0 < (d.den : ℝ) := by exact_mod_cast hd
  rw [rate, div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hd']
  exact_mod_cast (show 3*d.den ≤ d.num*2 by omega)

theorem cost_bound {i : ℕ} (hi : i < d.size) :
    |((d.get i).cost : ℝ)| ≤ d.bound := by
  have ok := h.2 i hi
  simp only [check] at ok
  split at ok
  · contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [abs_le]
  exact_mod_cast ok.1.1

private theorem local_bound (hs : Sign a b) (s : State) {x y : ℤ}
    (hp : d.Price (up a b s.dir) (up a b (step s).dir) x y) :
    weight d.rate a b s.pos + d.amp * (weight d.rate a b s.pos * tilt a b s) ≤
      weight d.rate a b (step s).pos * y - weight d.rate a b s.pos * x := by
  have hr : 0 < d.rate := by linarith [rate_ge h]
  have hd : 0 < (d.den:ℝ) := by exact_mod_cast (constants h).1
  have hn : 0 < (d.num:ℝ) := by
    exact_mod_cast (show 0 < d.num by have := constants h; omega)
  have hw : weight d.rate a b (step s).pos = weight d.rate a b s.pos *
      (if up a b (step s).dir then d.rate else d.rate⁻¹) := by
    have he : k a b (step s).pos = k a b s.pos + k a b (vec (step s).dir) := by
      change k a b (s.pos + vec (step s).dir) = _
      simp only [k, Prod.fst_add, Prod.snd_add]
      ring
    unfold weight
    rw [he, zpow_add₀ hr.ne', k_vec hs]
    split <;> simp
  rw [hw]
  have hp' : 1 + (x:ℝ) + d.amp * tilt a b s ≤
      (if up a b (step s).dir then d.rate else d.rate⁻¹) * y := by
    unfold Price at hp
    unfold tilt rate
    cases h₀ : up a b s.dir <;> cases h₁ : up a b (step s).dir <;>
      simp [h₀,h₁,inv_div] at hp ⊢ <;>
      rw [div_mul_eq_mul_div] <;> try rw [← sub_le_iff_le_add]
    all_goals
      rw [le_div_iff₀ (by assumption)]
      first | exact_mod_cast (by linarith only [hp] : (1+x-d.amp)*d.num ≤ d.den*y)
            | exact_mod_cast (by linarith only [hp] : (1+x+d.amp)*d.num ≤ d.den*y)
            | exact_mod_cast (by linarith only [hp] : (1+x-d.amp)*d.den ≤ d.num*y)
            | exact_mod_cast (by linarith only [hp] : (1+x+d.amp)*d.den ≤ d.num*y)
  linarith only [mul_le_mul_of_nonneg_left hp' (weight_pos hr a b s.pos).le]

theorem telescope (hs : Sign a b) (s : State) (n : ℕ) {j : ℕ}
    (hj : d.Seen a b (run s n) j) :
    ∃ i, d.Seen a b s i ∧
    (∑ t ∈ range n, weight d.rate a b (run s t).pos) +
      d.amp * (∑ t ∈ range n, weight d.rate a b (run s t).pos * tilt a b (run s t)) ≤
      weight d.rate a b (run s n).pos * (d.get j).cost -
      weight d.rate a b s.pos * (d.get i).cost := by
  induction n generalizing j with
  | zero => exact ⟨j,hj,by simp [run]⟩
  | succ n ih =>
    obtain ⟨l,hl,hp⟩ := prepend h hs (run s n) hj
    obtain ⟨i,hi,bound⟩ := ih hl
    refine ⟨i,hi,?_⟩
    rw [sum_range_succ, sum_range_succ, run]
    linarith only [bound,local_bound h hs (run s n) hp]

theorem weighted_bound (hs : Sign a b) (B : Finset Point) (s : State) (n : ℕ)
    (inside : ∀ i ≤ n, (run s i).pos ∈ B) :
    (∑ t ∈ range n, weight d.rate a b (run s t).pos) ≤
      (2*(d.bound:ℝ)+d.amp) * ∑ p ∈ B, weight d.rate a b p := by
  let f := weight d.rate a b
  have pos (p : Point) : 0 < f p := weight_pos (by linarith [rate_ge h]) a b p
  have bd : 0 ≤ (d.bound:ℝ) := by exact_mod_cast (constants h).2.2.2
  have amp : 0 ≤ (d.amp:ℝ) := by exact_mod_cast (constants h).2.2.1
  have single (p : Point) (hp : p ∈ B) (l : ℕ) (hl : l < d.size) :
      |f p * (d.get l).cost| ≤ d.bound * ∑ q ∈ B, f q := by
    rw [abs_mul, abs_of_pos (pos p),mul_comm (d.bound:ℝ)]
    exact mul_le_mul (single_le_sum (f := f) (fun q _ => (pos q).le) hp)
      (cost_bound h hl) (abs_nonneg _) (sum_nonneg (fun q _ => (pos q).le))
  obtain ⟨j,hj⟩ := begin_run h a b (run s n)
  obtain ⟨i,hi,estimate⟩ := telescope h hs s n hj
  have finish := (abs_le.mp (single _ (inside n le_rfl) j hj.1)).2
  have start := (abs_le.mp (single s.pos (inside 0 (Nat.zero_le _)) i hi.1)).1
  have ht := tilt_bound hs f B s n (fun t ht => inside t ht.le)
  simp_rw [abs_of_pos (pos _)] at ht
  dsimp [f] at start finish ht
  linarith only [estimate,start,finish,mul_le_mul_of_nonneg_left (abs_le.mp ht).1 amp]

theorem duration (N : ℕ) (s : State) (n : ℕ)
    (inside : ∀ i ≤ n, InBoard N N (run s i).pos) :
    (n:ℝ) ≤ 9*(2*(d.bound:ℝ)+d.amp)*d.rate^(N-1) := by
  have bd : 0 ≤ (d.bound:ℝ) := by exact_mod_cast (constants h).2.2.2
  have amp : 0 ≤ (d.amp:ℝ) := by exact_mod_cast (constants h).2.2.1
  apply sum_bound (rate_ge h) (by positivity) N s
  exact fun _ _ hs => weighted_bound h hs _ _ _ fun i hi => mem_cells.mpr (inside i hi)

end Langton.Diagonal.Table
