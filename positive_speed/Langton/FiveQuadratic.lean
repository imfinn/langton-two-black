import Langton.BoardLowerExact
import Langton.BoardUpper
import Langton.SquareCubic

/-! The greatest first-exit time of an N-column rectangle of height five
has quadratic order. Both heading parity classes and every internal
starting cell are allowed. Nothing is assumed about the trajectory after
the exit. -/
namespace Langton

open Asymptotics Filter

def fiveExits (N : ℕ) : Set ℕ := Times N 5 (FirstExit N 5)

noncomputable def maxFiveExit (N : ℕ) := sSup (fiveExits N)

def fiveUpper (N : ℕ) := 24 * (N*N / 4) + 4*(N-1) + 2

theorem fiveRows_firstExit (c : State) (N : ℕ) :
    ∃ t ≤ fiveUpper N, FirstExit N 5 c t := by
  classical
  have exists_exit : ∃ i, ¬ InBoard N 5 (run c i).pos := by
    by_contra! h
    have he : fiveUpper N + 1 ≤ fiveUpper N :=
      fiveRows_upper c N _ (fun i _ => h i)
    omega
  have inside (j : ℕ) (hj : j < Nat.find exists_exit) :
      InBoard N 5 (run c j).pos := not_not.mp (Nat.find_min exists_exit hj)
  exact ⟨_,fiveRows_upper c N _ inside,firstExit_of_prefix inside (Nat.find_spec exists_exit)⟩

theorem fiveRows_witness (N : ℕ) (h : 18 ≤ N) :
    ∃ c t, StartsIn N 5 c ∧ FiniteInk c ∧ FirstExit N 5 c t ∧
      (run c t).pos = (3,-1) ∧
      t = 8*((N-18)/4)*((N-18)/4)+120*((N-18)/4)+313 ∧
      N*N + 18*N ≤ 2*t + 193 := by
  obtain ⟨s,t,hb,ht,hout,he,hl⟩ := fiveRows_exact_lower N h
  have pos : 0 < t := by omega
  have start : StartsIn N 5 s := ⟨ht 0 pos,hb⟩
  have ex : FirstExit N 5 s t := firstExit_of_prefix ht (by rw [hout]; simp [InBoard])
  exact ⟨s,t,start,start.finite,ex,hout,he,hl⟩

/-- The supremum is attained, with the lower bound written over ℕ
to avoid rounding for odd widths. -/
theorem fiveRows_quadratic (N : ℕ) (h : 18 ≤ N) :
    IsGreatest (fiveExits N) (maxFiveExit N) ∧
    N*N + 18*N ≤ 2 * maxFiveExit N + 193 ∧
    maxFiveExit N ≤ 24 * (N*N / 4) + 4*(N-1) + 2 := by
  obtain ⟨s,t,hs,_,ht,_,_,hl⟩ := fiveRows_witness N h
  have hm : t ∈ fiveExits N := ⟨s,hs,ht⟩
  have ub (i : ℕ) (hi : i ∈ fiveExits N) : i ≤ fiveUpper N := by
    obtain ⟨c,_,he⟩ := hi
    obtain ⟨u,hu,hu'⟩ := fiveRows_firstExit c N
    rwa [he.unique hu']
  have bd : BddAbove (fiveExits N) := ⟨fiveUpper N,fun {i} => ub i⟩
  have att : maxFiveExit N ∈ fiveExits N := Nat.sSup_mem ⟨_,hm⟩ bd
  have low : t ≤ maxFiveExit N := le_csSup bd hm
  exact ⟨⟨att, fun _ hi => le_csSup bd hi⟩, by omega, ub _ att⟩

/-- The earlier bound follows even without using the full exit formula. -/
theorem fiveRows_original (N : ℕ) (h : 18 ≤ N) :
    N*N + 16*N ≤ 2 * maxFiveExit N + 186 := by
  have hl := (fiveRows_quadratic N h).2.1
  omega

theorem fiveRows_theta :
    (fun N : ℕ => (maxFiveExit N : ℝ)) =Θ[atTop] (fun N : ℕ => (N:ℝ)^2) := by
  constructor
  · apply IsBigO.of_bound 7
    filter_upwards [eventually_ge_atTop 18] with N h
    have hu := (fiveRows_quadratic N h).2.2
    have b : maxFiveExit N ≤ 7 * N^2 := by
      have he : 4*(N*N/4) ≤ N*N := by omega
      nlinarith [Nat.sub_le N 1]
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (maxFiveExit N)),
      abs_of_nonneg (sq_nonneg (N:ℝ))]
    exact_mod_cast b
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop 18] with N h
    have hl := (fiveRows_quadratic N h).2.1
    have b : N^2 ≤ 2 * maxFiveExit N := by rw [sq]; omega
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (maxFiveExit N)),
      abs_of_nonneg (sq_nonneg (N:ℝ))]
    exact_mod_cast b

end Langton
