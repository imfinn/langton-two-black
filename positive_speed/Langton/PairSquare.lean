import Langton.PairSeam

/-! # The outer four cuts at either end of a square

The wall pair gives a quadratic bound at the second cut. At the next
two cuts the two-column transfer still gives a cubic bound. There are
only eight such cuts, so their total contribution is within the cubic
budget even though their individual bounds need not all be quadratic.
-/
namespace Langton
open SquareSeam PairGate Finset

/-- A comparison in both directions between the exterior cuts of any
two consecutive columns. The columns have indices i+1 and i+2. -/
theorem square_pair_transfer {N t : ℕ} {s : State} (ht : FirstExit N N s t) (i : ℕ) :
    crossings s t (i+2) ≤ 4*(N*N/4) + 4*N*crossings s t i + 2 ∧
    crossings s t i ≤ 4*(N*N/4) + 4*N*crossings s t (i+2) + 2 := by
  by_cases zero : t = 0
  · subst t; simp [crossings,BoardUpper.tally]
  have stay := prior ht (by omega)
  have l := transfer ((i:ℤ)+1) s (t-1) stay
  have r := transfer ((N:ℤ)-(i+3)) (reverse N s) (t-1) (reverse_stay stay)
  rw [reverse_count,reverse_count,
      show (N:ℤ)-(N-(i+3)+2) = i+1 by omega,
      show (N:ℤ)-(N-(i+3)) = (i+1)+2 by omega] at r
  unfold crossings
  simp only [Nat.cast_add,Nat.cast_ofNat,show (i:ℤ)+2+1 = i+1+2 by omega]
  unfold count at l r
  constructor
  · exact_mod_cast l
  · exact_mod_cast r

/-- Both second seams, arbitrary paint and initial pose. -/
theorem square_second_seam {N t : ℕ} {s : State} (ht : FirstExit N N s t)
    (hN : 3 ≤ N) (i : ℕ) (hi : i = 1 ∨ i = N-3) :
    crossings s t i ≤ 4*(N*N/4) + 2 := by
  by_cases zero : t = 0
  · subst t; simp [crossings,BoardUpper.tally]
  have stay := prior ht (by omega)
  rcases hi with rfl|rfl
  · have h := wall_bound s (t-1) stay
    unfold count at h
    unfold crossings
    norm_num
    exact_mod_cast h
  · have h := wall_bound (reverse N s) (t-1) (reverse_stay stay)
    rw [reverse_count,show (N:ℤ)-2 = ↑(N-3:ℕ)+1 by omega] at h
    unfold count at h
    unfold crossings
    exact_mod_cast h

namespace SquareSeam

/-- 0-based cut index. The two nearest cuts at each end are quadratic. -/
theorem near {N t i : ℕ} {s : State} (ht : FirstExit N N s t)
    (hi : i < N-1) (edge : i < 2 ∨ N-3 ≤ i) :
    crossings s t i ≤ 4*(N*N/4) + 2 := by
  by_cases e : i = 0 ∨ i = N-2
  · have h : crossings s t i ≤ 2*(N*N/4)+2 := by
      rcases e with rfl|rfl
      · exact Boundary.outer_seam (by omega : 2 ≤ N) s ht true
      · exact Boundary.outer_seam (by omega : 2 ≤ N) s ht false
    omega
  exact square_second_seam ht (by omega) i (by omega)

/-- Even allowing cubic growth at cuts 3 and 4 leaves room in the
total budget for both pairs of boundary layers. -/
theorem outer_four {N t i : ℕ} {s : State} (ht : FirstExit N N s t)
    (hi : i < N-1) (edge : i < 4 ∨ N-5 ≤ i) :
    crossings s t i ≤ 8*N^3 := by
  have hN : 2 ≤ N := by omega
  have sm : 4*(N*N/4)+2 ≤ 2*N^2 := by
    rw [sq]
    have := Nat.mul_le_mul hN hN
    omega
  have ub : 4*(N*N/4)+4*N*(4*(N*N/4)+2)+2 ≤ 8*N^3 := by
    have small : 4*(N*N/4)+2 ≤ 3*N^2/2 := by
      rw [sq]
      have := Nat.mul_le_mul hN hN
      omega
    have cube : N^2 ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have big : 4*N*(4*(N*N/4)+2) ≤ 6*N^3 := by
      have h := Nat.mul_le_mul_left (2*N)
        (show 2*(4*(N*N/4)+2) ≤ 3*N^2 by omega)
      convert h using 1 <;> ring
    omega
  by_cases e : i < 2 ∨ N-3 ≤ i
  · have := near ht hi e
    omega
  by_cases l : i < 4
  · have h := (square_pair_transfer ht (i-2)).1
    rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at h
    have := Nat.mul_le_mul_left (4*N) (near ht (by omega : i-2 < N-1) (.inl (by omega)))
    omega
  · have h := (square_pair_transfer ht i).2
    have := Nat.mul_le_mul_left (4*N) (near ht (by omega : i+2 < N-1) (.inr (by omega)))
    omega

def boundaryCuts (N : ℕ) : Finset ℕ := (range (N-1)).filter (fun i => i < 4 ∨ N-5 ≤ i)
def coreCuts (N : ℕ) : Finset ℕ := (range (N-1)).filter (fun i => 4 ≤ i ∧ i < N-5)

theorem boundary_card (N : ℕ) : (boundaryCuts N).card ≤ 8 := by
  have sub : boundaryCuts N ⊆ range 4 ∪ Ico (N-5) (N-1) := by
    intro i
    simp only [boundaryCuts,mem_filter,mem_range,mem_union,mem_Ico]
    omega
  have := (card_le_card sub).trans (card_union_le ..)
  rw [card_range,Nat.card_Ico] at this
  omega

theorem boundary_sum {N t : ℕ} {s : State} (ht : FirstExit N N s t) :
    ∑ i ∈ boundaryCuts N, crossings s t i ≤ 64*N^3 := by
  calc
    _ ≤ ∑ _i ∈ boundaryCuts N, 8*N^3 := by
      apply sum_le_sum
      intro i hi
      simp only [boundaryCuts,mem_filter,mem_range] at hi
      exact outer_four ht hi.1 hi.2
    _ = (boundaryCuts N).card * (8*N^3) := by simp
    _ ≤ 8*(8*N^3) := Nat.mul_le_mul_right _ (boundary_card N)
    _ = _ := by ring

theorem total_split (N : ℕ) (s : State) (t : ℕ) :
    total N s t = (∑ i ∈ boundaryCuts N, crossings s t i) +
      (∑ i ∈ coreCuts N, crossings s t i) := by
  have e : range (N-1) = boundaryCuts N ∪ coreCuts N := by
    ext i
    simp only [boundaryCuts,coreCuts,mem_union,mem_filter,mem_range]; omega
  have d : Disjoint (boundaryCuts N) (coreCuts N) := by
    simp only [disjoint_left,boundaryCuts,coreCuts,mem_filter,mem_range]
    intro i; omega
  unfold total
  rw [e,sum_union d]

def CoreBudget (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    ∑ i ∈ coreCuts N, crossings s t i ≤ C*N^3

theorem core_to_average {C : ℕ} (h : CoreBudget C) : Average (2*(64+C)) := by
  intro N s t hs ht
  by_cases e : N ≤ 1
  · simp [total,show N-1 = 0 by omega]
  calc
    total N s t ≤ 64*N^3 + C*N^3 := by
      rw [total_split]
      exact Nat.add_le_add (boundary_sum ht) (h N s t hs ht)
    _ = N*((64+C)*N^2) := by ring
    _ ≤ (2*(N-1))*((64+C)*N^2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end SquareSeam

theorem square_cubic_iff_core :
    (∃ C : ℕ, ∀ N, unrestrictedSquareExit N ≤ C*N^3) ↔ ∃ C, CoreBudget C := by
  rw [square_cubic_iff_average]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun N s t hs ht => ?_⟩
    have ub := h N s t hs ht
    rw [total_split] at ub
    have u := Nat.mul_le_mul_right (C*N^2) (Nat.sub_le N 1)
    rw [show N*(C*N^2) = C*N^3 by ring] at u
    omega
  · rintro ⟨C,h⟩
    exact ⟨_,core_to_average h⟩

end Langton
