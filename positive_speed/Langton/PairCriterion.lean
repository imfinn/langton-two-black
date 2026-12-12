import Langton.PairChronology

namespace Langton.PairChronology
open SquareSeam

/-- New sufficient condition. The chosen color can vary with the run. -/
def Budget (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    rarer s t ≤ C*N^2

theorem cubic_per_run {N t C : ℕ} {s : State} (hs : StartsIn N N s)
    (ht : FirstExit N N s t) (bound : rarer s t ≤ C*N^2) :
    t ≤ (4*C+9)*N^3 := by
  have hn : 0 < N := by
    have h := hs.1
    unfold InBoard at h; omega
  have sq : 1 ≤ N^2 := by exact Nat.one_le_pow 2 N hn
  have cu : 1 ≤ N^3 := by exact Nat.one_le_pow 3 N hn
  calc
    _ ≤ 2*N*(2*rarer s t + N^2 + 3)+1 := rarer_bound ht
    _ ≤ 2*N*(2*(C*N^2) + N^2 + 3*N^2)+N^3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) cu
    _ = _ := by ring

theorem average {C : ℕ} (b : Budget C) : Average (4*C+9) := by
  intro N s t hs ht
  by_cases small : N ≤ 1
  · simp [total,show N-1 = 0 by omega]
  have h := (endpoints hs ht).1.trans (cubic_per_run hs ht (b N s t hs ht))
  have g : (4*C+9)*N^3 ≤ 2*((N-1)*((4*C+9)*N^2)) := by
    calc
      _ = N*((4*C+9)*N^2) := by ring
      _ ≤ (2*(N-1))*((4*C+9)*N^2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  omega


/-- Some genuine runs have quadratically many equal pairs in total.
This is a lower bound on their sum, not on the less frequent color. -/
theorem many_twins (N : ℕ) (hN : 50 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧
      N^2 ≤ 160*(twins s t false + twins s t true + 1) := by
  obtain ⟨ha,lo⟩ := unrestricted_square_cubic N (by omega)
  obtain ⟨s,hs,ht⟩ := ha.1
  refine ⟨s,unrestrictedSquareExit N,hs,ht,?_⟩
  have cu : N^3 ≤ 80*(unrestrictedSquareExit N-1) := by
    have h := Nat.pow_le_pow_left (by omega : N ≤ 2*(N-25)) 3
    rw [mul_pow] at h; omega
  have a := time_bound ht
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
  rw [show N*N^2 = N^3 by ring]
  apply cu.trans
  rw [show ∀ z : ℕ, N*(160*z) = 80*(2*N*z) from fun z => by ring]
  exact Nat.mul_le_mul_left _ (by omega)

end Langton.PairChronology

namespace Langton
open PairChronology SquareSeam Asymptotics Filter

/-- Conditional only. The two-column direction calculation reduces the
cubic upper bound to counting the rarer type of equal diagonal reads. -/
theorem square_cubic_of_twins (h : ∃ C, Budget C) :
    (fun N : ℕ => (unrestrictedSquareExit N : ℝ)) =Θ[atTop] (fun N : ℕ => (N:ℝ)^3) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,hD⟩ := square_cubic_iff_average.mpr ⟨_,average h⟩
  constructor
  · apply IsBigO.of_bound (D:ℝ)
    filter_upwards with n
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      abs_of_nonneg (show 0 ≤ (n:ℝ)^3 by positivity)]
    exact_mod_cast hD n
  · apply IsBigO.of_bound 80
    filter_upwards [eventually_ge_atTop 50] with n hn
    have lower := (unrestricted_square_cubic n (by omega)).2
    have cube := Nat.pow_le_pow_left (by omega : n ≤ 2*(n-25)) 3
    rw [mul_pow] at cube
    have h : n^3 ≤ 80*unrestrictedSquareExit n := by omega
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      abs_of_nonneg (show 0 ≤ (n:ℝ)^3 by positivity)]
    exact_mod_cast h

end Langton
