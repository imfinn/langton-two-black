import Langton.TwinPassage
import Langton.TwinSquare

/-!
# A single ant can make cubically many equal pairs of both colors

For every sufficiently large side length an actual first exit has both
WW and BB at least N³/40. All pairs are reads exactly two steps apart.
This refutes the sufficient hypothesis in PairCriterion. It leaves the
question of a uniform cubic time upper bound open.
-/

namespace Langton.Twin
open PairChronology

def duration (n K : ℕ) := K*(40*n^2+160*n+83)+(K-1)*(4*n+17)

/-- Exact time and a count certified by summing only internal pairs. -/
theorem stack {n K N : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hx : 4*n+11 ≤ N)
    (hy : 10*K ≤ N) :
    ∃ s, StartsIn N N s ∧ FirstExit N N s (duration n K) ∧
      K*(n*(16*n+70)) ≤ twins s (duration n K) false + twins s (duration n K) true := by
  obtain ⟨s,hs,ht,h⟩ := square_large hK hx hy (TwinTile.route n hn)
  rw [hits_eq] at h
  exact ⟨s,hs,ht,h⟩

/-- The same family also has a cubic upper bound. No assertion is made
here about seeds outside the construction. -/
theorem duration_upper {n K N : ℕ} (hx : 4*n+11 ≤ N) (hy : 10*K ≤ N) :
    4*duration n K ≤ N^3 := by
  calc
    _ ≤ 4*(K*(40*n^2+160*n+83)+K*(4*n+17)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le K 1)) _)
    _ = K*(4*(40*n^2+164*n+100)) := by ring
    _ ≤ K*(10*(4*n+11)^2) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = 10*K*(4*n+11)^2 := by ring
    _ ≤ N*N^2 := Nat.mul_le_mul hy (Nat.pow_le_pow_left hx 2)
    _ = _ := by ring

/-- Simultaneous estimates with a witness for every N ≥ 15. -/
theorem witness (N : ℕ) (hN : 15 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧ (N-9)^3 ≤ 4*t ∧ 4*t ≤ N^3 ∧
      (N-9)^3 ≤ 10*(twins s t false + twins s t true) := by
  let n := (N-11)/4
  let K := N/10
  have hn : 1 ≤ n := by unfold n; omega
  have hk : 1 ≤ K := by unfold K; omega
  have hx : 4*n+11 ≤ N := by unfold n; omega
  have hy : 10*K ≤ N := by unfold K; omega
  obtain ⟨s,hs,ht,h⟩ := stack hn hk hx hy
  have a : N-9 ≤ 4*n+5 := by unfold n; omega
  have b : N-9 ≤ 10*K := by unfold K; omega
  have cube : (N-9)^3 ≤ 10*K*(4*n+5)^2 := by
    rw [show (N-9)^3 = (N-9)*(N-9)^2 by ring]
    exact Nat.mul_le_mul b (Nat.pow_le_pow_left a 2)
  refine ⟨s, duration n K, hs, ht, cube.trans ?_, duration_upper hx hy, cube.trans ?_⟩
  · calc
      _ = K*(10*(4*n+5)^2) := by ring
      _ ≤ K*(4*(40*n^2+160*n+83)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 4*(K*(40*n^2+160*n+83)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · calc
      _ = 10*(K*(4*n+5)^2) := by ring
      _ ≤ 10*(K*(n*(16*n+70))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
      _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Improved lower bound on the unrestricted maximum first-exit time. -/
theorem square_lower (N : ℕ) (hN : 15 ≤ N) :
    (N-9)^3 ≤ 4*unrestrictedSquareExit N := by
  obtain ⟨s,t,hs,ht,lo,_⟩ := witness N hN
  have finite : (allSquareExits N).Finite :=
    times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
  have mem : t ∈ allSquareExits N := ⟨s,hs,ht⟩
  exact lo.trans (Nat.mul_le_mul_left _ (le_csSup finite.bddAbove mem))

/-- The total black paint changes by at most N². Thus neither color can
account for the large sum alone. -/
theorem cubic_both (N : ℕ) (hN : 76 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧ (N-9)^3 ≤ 4*t ∧ 4*t ≤ N^3 ∧
      N^3 ≤ 40*rarer s t := by
  obtain ⟨s,t,hs,ht,tl,tu,lo⟩ := witness N (by omega)
  refine ⟨s,t,hs,ht,tl,tu,?_⟩
  have h := imbalance ht
  have sub : N^3 ≤ (N-9)^3+27*N^2 := by
    set m := N-9
    have eq : N = m+9 := by omega
    rw [eq]
    nlinarith
  have sq : 20 ≤ N^2 := by nlinarith
  have cu : 76*N^2 ≤ N^3 := by
    rw [show N^3 = N*N^2 by ring]
    exact Nat.mul_le_mul_right _ hN
  omega

theorem cubic_rarer (N : ℕ) (hN : 76 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧ N^3 ≤ 40*rarer s t := by
  obtain ⟨s,t,hs,ht,_,_,h⟩ := cubic_both N hN
  exact ⟨s,t,hs,ht,h⟩

/-- For each proposed constant, every sufficiently large side admits
a counterexample. -/
theorem exceeds (C N : ℕ) (hN : max 76 (40*C+1) ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧ C*N^2 < rarer s t := by
  obtain ⟨s,t,hs,ht,lo⟩ := cubic_rarer N (by omega)
  have h : 40*(C*N^2) < N^3 := by
    rw [← mul_assoc,show N^3 = N*N^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) 2)
  exact ⟨s,t,hs,ht,by omega⟩

theorem not_budget : ¬ ∃ C, Budget C := by
  rintro ⟨C,hC⟩
  obtain ⟨s,t,hs,ht,lt⟩ := exceeds C _ (le_refl _)
  exact (not_lt_of_ge (hC _ s t hs ht)) lt

end Langton.Twin
