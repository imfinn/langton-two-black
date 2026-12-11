import Langton.SquareCubic
import Langton.BoardUpperPlane

/-!
# What would suffice for a cubic upper bound?

Count crossings of the internal vertical seams of a square. The total
counts horizontal steps exactly, apart from the final exit. A quadratic
bound per seam would suffice. A quadratic bound on the *average* is
equivalent to a cubic time bound. Neither estimate is assumed elsewhere.

The existing cubic lower bound forces at least one seam to carry
quadratically many crossings for some starts.
-/
namespace Langton
open Finset Filter Asymptotics
namespace SquareSeam

open BoardUpper

/-- Crossings in either direction between columns i and i+1 among the first
t-1 moves. At first exit t these are exactly the moves with both ends inside. -/
def crossings (s : State) (t i : ℕ) : ℕ :=
  tally (fun j => (run s j).pos.1) (↑i+1) (t-1)

def total (N : ℕ) (s : State) (t : ℕ) := ∑ i ∈ range (N-1), crossings s t i

/-- Sufficient condition. The constant must be uniform in the side length,
initial paint, pose and choice of seam. -/
def Uniform (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    ∀ i < N-1, crossings s t i ≤ C*N^2

/-- The average version avoids dividing by zero on small squares. -/
def Average (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    total N s t ≤ (N-1)*(C*N^2)

private theorem moves (N : ℕ) (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) :
    2 * (∑ i ∈ range (N-1), tally (fun j => (run s j).pos.1) (↑i+1) q)
      + offset (run s q) = q + offset s := by
  induction q with
  | zero => simp [run,tally]
  | succ q ih =>
    specialize ih (fun j hj => stay j (by omega))
    let p := run s q
    have b₁ := stay q (by omega)
    have b₂ := stay (q+1) le_rfl
    rw [run] at b₂
    change InBoard N N p.pos at b₁
    change InBoard N N (step p).pos at b₂
    unfold InBoard at b₁ b₂
    change 2 * _ + offset p = _ at ih
    simp only [tally, sum_add_distrib]
    have axis := step_axis p
    cases h : horizontal p.dir with
    | true =>
      have he : (run s (q+1)).pos.1 = (run s q).pos.1 := step_v p h
      simp only [he,iff_self,↓reduceIte,sum_const_zero,add_zero]
      have hp : offset p = 0 := by simp [offset,h]
      have hn : offset (run s (q+1)) = 1 := by
        change offset (step p) = 1
        simp [offset, axis, h]
      omega
    | false =>
      let j := (min p.pos.1 (step p).pos.1).toNat
      have motion := step_h N false p h
      simp only [BoardUpper.project,Bool.false_eq_true,↓reduceIte] at motion
      have hj : j ∈ range (N-1) := by
        rw [mem_range]
        unfold j
        split at motion <;> omega
      have cut (i : ℕ) :
          ((run s q).pos.1 < (i:ℤ)+1 ↔ (run s (q+1)).pos.1 < (i:ℤ)+1) ↔ i ≠ j := by
        change (p.pos.1 < _ ↔ (step p).pos.1 < _) ↔ _
        unfold j
        split at motion <;> omega
      have one : ∑ i ∈ range (N-1), (if i ≠ j then 0 else 1 : ℕ) = 1 := by
        rw [sum_eq_single_of_mem j hj]
        · simp
        · intro i _ hij
          simp [hij]
      simp only [cut, one]
      have hp : offset p = 1 := by simp [offset,h]
      have hn : offset (run s (q+1)) = 0 := by
        change offset (step p) = 0
        simp [offset, axis, h]
      omega

theorem endpoints {N t : ℕ} {s : State} (hs : StartsIn N N s) (ht : FirstExit N N s t) :
    2 * total N s t ≤ t ∧ t ≤ 2 * total N s t + 2 := by
  have pos : 0 < t := by
    by_contra! h
    have := ht.1
    exact this ((show t = 0 by omega).symm ▸ hs.1)
  have m := moves N s (t-1) (fun j hj => by
    by_contra ho
    exact (not_le.mpr (show j < t by omega)) (ht.2 ho))
  change 2 * total N s t + offset (run s (t-1)) = t-1 + offset s at m
  have := offset_le s
  have := offset_le (run s (t-1))
  omega

theorem Uniform.average {C : ℕ} (h : Uniform C) : Average C := by
  intro N s t hs ht
  unfold total
  calc
    _ ≤ ∑ _i ∈ range (N-1), C*N^2 :=
      sum_le_sum fun i hi => h N s t hs ht i (mem_range.mp hi)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem upper_of_average {C : ℕ} (h : Average C) (N : ℕ) :
    unrestrictedSquareExit N ≤ 2*((N-1)*(C*N^2))+2 := by
  by_cases ne : (allSquareExits N).Nonempty
  · have fin : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have att : unrestrictedSquareExit N ∈ allSquareExits N := Nat.sSup_mem ne fin.bddAbove
    obtain ⟨s,hs,ht⟩ := att
    have := (endpoints hs ht).2
    have := h N s _ hs ht
    omega
  · rw [unrestrictedSquareExit, Set.not_nonempty_iff_eq_empty.mp ne]
    simp

end SquareSeam
open SquareSeam

theorem square_upper_of_seams {C : ℕ} (h : Uniform C) (N : ℕ) :
    unrestrictedSquareExit N ≤ 2*((N-1)*(C*N^2))+2 :=
  upper_of_average h.average N


/-- An average of O(N²) crossings per seam is equivalent to an O(N³)
exit time. All constants in this formulation are uniform even for small N. -/
theorem square_cubic_iff_average :
    (∃ C : ℕ, ∀ N, unrestrictedSquareExit N ≤ C*N^3) ↔ ∃ C, Average C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro N s t hs ht
    by_cases low : N ≤ 1
    · simp [total,show N-1 = 0 by omega]
    have fin : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have ht' : t ≤ unrestrictedSquareExit N :=
      le_csSup fin.bddAbove (show t ∈ allSquareExits N from ⟨s,hs,ht⟩)
    have bound := (endpoints hs ht).1.trans (ht'.trans (h N))
    have twice : C*N^3 ≤ 2*((N-1)*(C*N^2)) := by
      calc
        _ = N*(C*N^2) := by ring
        _ ≤ (2*(N-1))*(C*N^2) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    omega
  · rintro ⟨C,h⟩
    refine ⟨2*C+2, fun N => ?_⟩
    by_cases h₀ : N = 0
    · have no : allSquareExits N = ∅ := by
        rw [← Set.not_nonempty_iff_eq_empty]
        rintro ⟨t,s,hs,_⟩
        have p := hs.1
        unfold InBoard at p
        omega
      simp [unrestrictedSquareExit,no]
    have incr : (N-1)*(C*N^2) ≤ N*(C*N^2) :=
      Nat.mul_le_mul_right _ (Nat.sub_le N 1)
    have pos : 0 < N^3 := pow_pos (by omega : 0 < N) _
    calc
      _ ≤ 2*((N-1)*(C*N^2))+2 := upper_of_average h N
      _ ≤ 2*(N*(C*N^2))+2*N^3 := by omega
      _ = _ := by ring

/-- Conditional matching cubic order, using the existing lower family. -/
theorem square_cubic_of_seams (h : ∃ C, Uniform C) :
    (fun N : ℕ => (unrestrictedSquareExit N : ℝ)) =Θ[atTop] (fun N : ℕ => (N:ℝ)^3) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := square_cubic_iff_average.mpr ⟨C,hC.average⟩
  constructor
  · apply IsBigO.of_bound (D:ℝ)
    filter_upwards with N
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      abs_of_nonneg (show 0 ≤ (N:ℝ)^3 by positivity)]
    exact_mod_cast hD N
  · apply IsBigO.of_bound 80
    filter_upwards [eventually_ge_atTop 50] with N hn
    have low := (unrestricted_square_cubic N (by omega)).2
    have cube : N^3 ≤ 8*(N-25)^3 := by
      have a := Nat.pow_le_pow_left (by omega : N ≤ 2*(N-25)) 3
      rw [mul_pow] at a
      exact a
    have hu : N^3 ≤ 80 * unrestrictedSquareExit N := by omega
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      abs_of_nonneg (show 0 ≤ (N:ℝ)^3 by positivity)]
    exact_mod_cast hu

/-- A universal bound per seam cannot have subquadratic growth. -/
theorem square_heavy_seam (N : ℕ) (hN : 26 ≤ N) :
    ∃ (s : State) (t i : ℕ), StartsIn N N s ∧ FirstExit N N s t ∧ i < N-1 ∧
      (N-25)^3 + 700 ≤ 20*((N-1)*crossings s t i) := by
  obtain ⟨hmax,hlo⟩ := unrestricted_square_cubic N hN
  obtain ⟨s,hs,ht⟩ := hmax.1
  let t := unrestrictedSquareExit N
  have ne : (range (N-1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,hi'⟩ := exists_max_image (range (N-1)) (crossings s t) ne
  have sum : total N s t ≤ (N-1)*crossings s t i := by
    calc
      _ ≤ ∑ _j ∈ range (N-1), crossings s t i := sum_le_sum hi'
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  refine ⟨s,t,i,hs,ht,mem_range.mp hi,?_⟩
  have := (endpoints hs ht).2
  unfold t at *
  omega

end Langton
