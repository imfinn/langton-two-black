import Langton.F63Nests

/-! B86 §§2–3 under the uniform line occupancy available in B91/92.
Dates are unshifted calls. Both lifetime endpoints are excluded. -/

namespace Langton.F63
open Finset

def lineDates (c : State) (T : ℕ) (col : Bool) (I : V) : Finset ℕ :=
  (range T).filter (fun t => I.w < t+1 ∧ t+1 < I.r ∧
    axis col I.site = axis col (run c t).pos)

def costly (c : State) (T : ℕ) (S : Finset V) (col : Bool) (N : ℕ) :=
  S.filter (fun I => N ≤ (lineDates c T col I).card)

variable {c : State} {T K N : ℕ} {S : Finset V} {col : Bool}

/-- At a date, every interval charged on this line is alive on the
pre-read cut. The bound counts all intervening calls, including holes. -/
theorem line_charge (c : State)
    (cap : ∀ t < T, ∀ z, (lineAt S t col z).card ≤ K) :
    (∑ I ∈ S, (lineDates c T col I).card) ≤ K*T := by
  let P (I : V) (t : ℕ) :=
    I.w < t+1 ∧ t+1 < I.r ∧ axis col I.site = axis col (run c t).pos
  classical
  calc
    _ = ∑ I ∈ S, ∑ t ∈ range T, if P I t then 1 else (0 : ℕ) := by
      simp [sum_boole,lineDates,P]
    _ = ∑ t ∈ range T, (S.filter (fun I => P I t)).card := by
      rw [sum_comm]
      simp [sum_boole,P]
    _ ≤ ∑ _ ∈ range T, K := by
      refine sum_le_sum (fun t ht => le_trans (card_le_card ?_)
        (cap t (mem_range.mp ht) (axis col (run c t).pos)))
      intro I hi
      obtain ⟨m,l,r,e⟩ := mem_filter.mp hi
      exact mem_lineAt.mpr ⟨m,⟨by omega,by omega⟩,e⟩
    _ = _ := by simp [mul_comm]

/-- The integral tail bound before any division, including zero T or N. -/
theorem costly_mul (c : State) (N : ℕ)
    (cap : ∀ t < T, ∀ z, (lineAt S t col z).card ≤ K) :
    (costly c T S col N).card * N ≤ K*T := by
  calc
    _ = ∑ _ ∈ costly c T S col N, N := by simp
    _ ≤ ∑ I ∈ costly c T S col N, (lineDates c T col I).card :=
      sum_le_sum (fun I h => (mem_filter.mp h).2)
    _ ≤ ∑ I ∈ S, (lineDates c T col I).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := line_charge c cap

theorem costly_fraction (c : State) (ht : 0 < T) (hn : 0 < N)
    (cap : ∀ t < T, ∀ z, (lineAt S t col z).card ≤ K) :
    ((costly c T S col N).card : ℝ) / T ≤ (K : ℝ) / N := by
  apply (div_le_div_iff₀ (by exact_mod_cast ht) (by exact_mod_cast hn)).mpr
  exact_mod_cast costly_mul c N cap

/-- In particular there is no exceptional-writer term after B91's
deletions. The denominator is the entire observation length. -/
theorem costly_of_no_pair {R k D L : ℕ} {rank : V → ℕ}
    (hs : Sound c T S) (full : ∀ I ∈ S, Full T I)
    (hr : Ranked S R k rank) (hL : 0 < L)
    (none : ∀ I ∈ S, ∀ J ∈ S, ¬ NestPair D L I J)
    (col : Bool) (ht : 0 < T) (hn : 0 < N) :
    ((costly c T S col N).card : ℝ) / T ≤ ((L + k*(max R D+1)*L : ℕ) : ℝ) / N :=
  costly_fraction c ht hn (fun t _ z => pair_occupancy hs full hr hL none t col z)

end Langton.F63
