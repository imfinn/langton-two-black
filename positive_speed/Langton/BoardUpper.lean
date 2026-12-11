import Langton.BoardUpperPlane

/-!
The sum of the smaller side sizes over all internal seams of a strip of
length N is floor(N² / 4). Summing the two-sided crossing estimate and
counting the interleaved vertical moves gives the exit bound.
-/
namespace Langton

namespace BoardUpper

open Finset

theorem total_depth (N : ℕ) :
    ∑ i ∈ range (N-1), min (i+1) (N-(i+1)) = N*N/4 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    match N with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      have small := ih n (by omega)
      have eq : (n+2)*(n+2) = n*n + 4*n + 4 := by ring
      cases n with
      | zero => decide
      | succ n =>
        rw [show n+1+2-1 = n+1+1 by omega, sum_range_succ, sum_range_succ']
        have sub : ∑ i ∈ range n, min (i+1+1) (n+1+2-(i+1+1)) =
            (n+1)*(n+1)/4 + n := by
          calc
            _ = ∑ i ∈ range n, (min (i+1) (n+1-(i+1)) + 1) := by
              apply sum_congr rfl
              intro i hi
              rw [mem_range] at hi
              omega
            _ = _ := by
              rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
              rw [Nat.add_sub_cancel] at small
              rw [small]
        rw [sub, eq]
        omega

theorem total_tally {N q : ℕ} (r : Track N q) (k : ℕ) (hk : k ≤ q) :
    ∑ i ∈ range (N-1), tally r.x (↑i+1) k = k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    have p := r.motion k hk
    have p' := r.bound k (by omega)
    have u := r.bound (k+1) hk
    let j := (min (r.x k) (r.x (k+1))).toNat
    have hj : j ∈ range (N-1) := by
      rw [mem_range]
      unfold j
      split at p <;> omega
    have cut (i : ℕ) : (r.x k < (i:ℤ)+1 ↔ r.x (k+1) < (i:ℤ)+1) ↔ i ≠ j := by
      unfold j
      split at p <;> omega
    simp only [tally, sum_add_distrib, ih (by omega), cut]
    congr 1
    rw [sum_eq_single_of_mem j hj]
    · simp
    · intro i _ hij
      simp [hij]

theorem reflect_tally (N : ℕ) (s : State) (z : ℤ) (k : ℕ) :
    tally (fun i => project N true (sample s i).pos.1) (N-z) k =
      tally (fun i => project N false (sample s i).pos.1) z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tally, tally, ih]
    unfold project
    simp only [if_true, Bool.false_eq_true, if_false]
    split_ifs <;> omega

theorem strip_estimate (N q : ℕ) (s : State)
    (h : ∀ j ≤ q, Bounded N (sample s j)) :
    q ≤ 12 * (N*N / 4) + 2*(N-1) := by
  let f := trackOf N q false s h
  let g := trackOf N q true s h
  calc
    q = ∑ i ∈ range (N-1), tally f.x (↑i+1) q := (total_tally f q le_rfl).symm
    _ ≤ ∑ i ∈ range (N-1), (12 * min (i+1) (N-(i+1)) + 2) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      have hl := f.seam ((i:ℤ)+1) (N-(i+1)-1) (by omega)
      have hr := g.seam (N-((i:ℤ)+1)) i (by omega)
      have hr' : tally f.x (↑i+1) q ≤ 12*(i+1)+2 :=
        (reflect_tally N s (↑i+1) q) ▸ hr
      omega
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, total_depth, sum_const, card_range, smul_eq_mul, mul_comm (N-1)]

end BoardUpper

open BoardUpper in
/-- For arbitrary paint and any initial heading, a prefix whose every
read lies in an N by 5 rectangle satisfies this quadratic upper bound.
In particular the first exit, including the exit move, is no later
than this many steps. -/
theorem fiveRows_upper (c : State) (N t : ℕ)
    (h : ∀ i < t, 0 ≤ (run c i).pos.1 ∧ (run c i).pos.1 < (N : ℤ) ∧
      0 ≤ (run c i).pos.2 ∧ (run c i).pos.2 < 5) :
    t ≤ 24 * (N*N / 4) + 4*(N-1)+2 := by
  by_cases h₀ : t = 0
  · omega
  let q := (t-1)/2
  have hs : ∀ j ≤ q, Bounded N (sample c j) := by
    intro j hj
    exact h _ (by unfold q at hj; omega)
  have := strip_estimate N q c hs
  unfold q at this
  omega

end Langton
