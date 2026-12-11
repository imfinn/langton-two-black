import Langton.CriticalBudget
import Langton.CriticalCertificate
import Langton.SquareCubic

/-!
# An upper bound at the critical base

On each signed diagonal, the second weight pays for a step when the
leading weight gives zero gain. A half-step deficit in a single
diagonal is allowed, since we combine four of them.
-/
namespace Langton
open Diagonal Filter Asymptotics

namespace Diagonal.Critical
open Finset

variable {d : Duo} (h : d.Valid) {a b : ℤ}
include h

theorem telescope (hs : Sign a b) (N : ℕ) (s : State) (n : ℕ) {j : ℕ}
    (hj : d.Seen a b (run s n) j) :
    ∃ i, d.Seen a b s i ∧
    (∑ t ∈ range n, (wt slow a b N (run s t).pos - 1/2)) +
      (∑ t ∈ range n, fee a b N (run s t).pos * tilt a b (run s t)) ≤
      head a b N (run s n) (d.get j).cost - head a b N s (d.get i).cost := by
  induction n generalizing j with
  | zero => exact ⟨j,hj,by simp [run]⟩
  | succ n ih =>
    obtain ⟨l,hl,hp⟩ := Duo.prepend h hs (run s n) hj
    obtain ⟨i,hi,estimate⟩ := ih hl
    refine ⟨i,hi,?_⟩
    rw [sum_range_succ,sum_range_succ,run]
    linarith only [estimate,advance hs N (run s n) hp]

theorem duration (N : ℕ) (s : State) (n : ℕ)
    (inside : ∀ i ≤ n, InBoard N N (run s i).pos) :
    (n:ℝ) ≤ 36 * (3 * (limit:ℝ)) * alpha^(N-1) := by
  apply pair_sum_bound (T := slow) le_rfl alpha_bounds.1 (by norm_num [limit]) N s
  intro a b hs
  obtain ⟨j,hj⟩ := Duo.begin_run h a b (run s n)
  obtain ⟨i,hi,est⟩ := telescope h hs N s n hj
  have start := (abs_le.mp (head_bound h hi (N := N) (inside 0 (Nat.zero_le _)))).1
  have finish := (abs_le.mp (head_bound h hj (inside n le_rfl))).2
  have flips := (abs_le.mp (fee_bound hs N s n inside)).1
  change _ ≤ 3 * (limit:ℝ) * ∑ p ∈ cells N, mass a b N p
  linarith only [start,finish,flips,est]

end Diagonal.Critical

open Diagonal.Critical

/-- Uniform in the paint, position and heading. Includes the exit step. -/
theorem square_critical_upper (N : ℕ) (s : State) (t : ℕ) (ht : FirstExit N N s t) :
    (t:ℝ) ≤ 1 + 76356000000 * ((3 + Real.sqrt 17)/4)^(N-1) := by
  cases t with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ n =>
    have est := duration criticalTable_valid N s n (fun i hi => by
      by_contra ho
      exact (not_le.mpr (Nat.lt_succ_of_le hi)) (ht.2 ho))
    norm_num [alpha, limit] at est
    push_cast
    linarith

theorem unrestricted_square_critical (N : ℕ) :
    (unrestrictedSquareExit N : ℝ) ≤ 1 + 76356000000 * ((3 + Real.sqrt 17)/4)^(N-1) := by
  by_cases h : (allSquareExits N).Nonempty
  · have finite : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have att : unrestrictedSquareExit N ∈ allSquareExits N := Nat.sSup_mem h finite.bddAbove
    obtain ⟨s, _, ht⟩ := att
    exact square_critical_upper N s _ ht
  · rw [unrestrictedSquareExit, Set.not_nonempty_iff_eq_empty.mp h]
    simp only [show sSup (∅ : Set ℕ) = 0 by simp, Nat.cast_zero]
    positivity

theorem square_exit_critical_bigO :
    (fun n : ℕ => (unrestrictedSquareExit n:ℝ)) =O[atTop]
      (fun n : ℕ => ((3 + Real.sqrt 17)/4)^n) := by
  apply IsBigO.of_bound 76356000001
  filter_upwards with n
  have h : 1 ≤ alpha := le_trans (by norm_num [slow]) alpha_bounds.1
  have hp : 0 < alpha := by linarith
  change ‖(unrestrictedSquareExit n:ℝ)‖ ≤ 76356000001 * ‖alpha^n‖
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_pos (pow_pos hp n)]
  have hh : (unrestrictedSquareExit n:ℝ) ≤ 1 + 76356000000 * alpha^(n-1) :=
    unrestricted_square_critical n
  linarith only [hh,pow_le_pow_right₀ h (Nat.sub_le n 1),one_le_pow₀ h (n := n)]

end Langton
