import Langton.MarkersCensus

/-!
A single uninterrupted episode realizes all the markers simultaneously.
Every witness lies inside its block, including in the final copy.  No
assumption about the ant's subsequent behaviour enters this argument.
-/

namespace Langton.Markers

theorem window_congr {f g : ℕ → Bool} {t u n : ℕ}
    (h : ∀ i < n, f (t+i) = g (u+i)) : window f t n = window g u n := by
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    rw [window, window, List.cons.injEq]
    refine ⟨h 0 (Nat.succ_pos _), ih ?_⟩
    intro i hi
    rw [Nat.add_assoc, Nat.add_assoc]
    exact h (1+i) (by omega)

theorem witness_offset {m : List Bool} (hm : m ∈ dictionary) :
    ∃ k, k + m.length ≤ 2752 ∧ window waveBit k m.length = m := by
  obtain ⟨⟨w,k⟩, h, rfl⟩ := List.mem_map.mp hm
  have hw := List.all_eq_true.mp witness_check (w,k) h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  exact ⟨k, hw⟩

theorem marker_properties {m : List Bool} (hm : m ∈ dictionary) :
    (5 ≤ m.length ∧ m.length ≤ 10) ∧ physical m = true ∧ onHighway m = false ∧
      onHighway m.dropLast = true ∧ onHighway m.tail = true := by
  have h := List.all_eq_true.mp marker_check m hm
  simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc] using h

/-- The same phase of each block witnesses a marker in the actual read stream. -/
theorem all_markers_of_wave {s : State} {t copies : ℕ} (h : HasWave s t copies) :
    ∀ m ∈ dictionary, ∃ k, k + m.length ≤ 2752 ∧
      ∀ j < copies, window (read s) (t + j * 2752 + k) m.length = m := by
  intro m hm
  obtain ⟨k, hk, hw⟩ := witness_offset hm
  refine ⟨k, hk, fun j hj => Eq.trans (window_congr ?_) hw⟩
  intro i hi
  rw [show t+j*2752+k+i = t+(k+i+j*2752) by omega, h _ (by omega)]
  simp only [waveBit, Nat.add_mul_mod_self_right]

/-- Counts distinct starting times before the end of the episode.
Windows are allowed to overlap and the seed is the same for all 36 bounds. -/
theorem marker_multiplicity {s : State} {t copies : ℕ} (h : HasWave s t copies) :
    ∀ m ∈ dictionary, copies ≤ ((Finset.range (t + copies * 2752)).filter
      (fun n => window (read s) n m.length = m)).card := by
  intro m hm
  obtain ⟨k, hk, hread⟩ := all_markers_of_wave h m hm
  have hm' := (marker_properties hm).1.1
  let f := fun j : ℕ => t + j * 2752 + k
  have hf : Function.Injective f := by
    intro i j he
    dsimp [f] at he
    omega
  have sub : (Finset.range copies).image f ⊆
      (Finset.range (t + copies * 2752)).filter (fun n => window (read s) n m.length = m) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega), hread j hj'⟩
  simpa only [Finset.card_image_of_injective _ hf, Finset.card_range] using Finset.card_le_card sub

end Langton.Markers
