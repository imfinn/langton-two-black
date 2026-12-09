import Langton.MarkersBlocks

/-!
A length-2,752 block and nine guard turns suffice to count all its ten-turn
windows, including those crossing the seam. The equality below counts only
starts in the stated episode, even if the preceding orbit had defects too.
-/

namespace Langton.Markers

open Census

private theorem checked : badPositions.length = 1324 ∧ flags badWords = waveFlags := by
  have he := block_check
  rw [block, ← List.range_eq_range'] at he
  simp only [← legal_bit, Prod.mk.injEq] at he
  exact he

theorem wave_positions :
    ((Finset.range 2752).filter (fun i => legal (window waveBit i 10) = false)).card = 1324 := by
  have e : badPositions.toFinset =
      (Finset.range 2752).filter (fun i => legal (window waveBit i 10) = false) := by
    ext i
    simp [badPositions, waveTen]
  have nd : badPositions.Nodup := List.nodup_range.filter _
  rw [← e, List.toFinset_card_of_nodup nd]
  exact checked.1

/-- Exactly 302 different ten-letter words occur at the 1,324 defect positions. -/
theorem wave_types :
    (((Finset.range 2752).filter (fun i => legal (window waveBit i 10) = false)).image
      (fun i => window waveBit i 10)).card = 302 := by
  let words := (allWords 10).filter fun w => waveFlags.testBit (code w)
  have e : ((Finset.range 2752).filter (fun i => legal (window waveBit i 10) = false)).image
      (fun i => window waveBit i 10) = words.toFinset := by
    ext w
    simp only [words, List.mem_toFinset, List.mem_filter, mem_allWords, ← checked.2,
      flag_iff, badWords, List.mem_map, badPositions, List.mem_range, Bool.not_eq_true',
      Finset.mem_image, Finset.mem_filter, Finset.mem_range, waveTen]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨window_length .., i, hi, rfl⟩
    · exact fun h => h.2
  rw [e, List.toFinset_card_of_nodup ((nodup_allWords 10).filter _)]
  exact distinct_check

theorem wave_window {s : State} {t copies : ℕ}
    (h : ∀ i, i < copies * 2752 + 9 → read s (t + i) = waveBit i)
    (i : ℕ) (hi : i < copies * 2752) :
    window (read s) (t+i) 10 = window waveBit (i%2752) 10 := by
  apply window_congr
  intro j hj
  rw [Nat.add_assoc, h _ (by omega)]
  unfold waveBit
  rw [Nat.mod_add_mod]

/-- Exact count for all full blocks with nine guard letters on their right. -/
theorem wave_defects {s : State} {t copies : ℕ}
    (h : ∀ i, i < copies * 2752 + 9 → read s (t + i) = waveBit i) :
    ((Finset.range (copies * 2752)).filter
      (fun i => legal (window (read s) (t + i) 10) = false)).card = copies * 1324 := by
  let bad := (Finset.range 2752).filter (fun i => legal (window waveBit i 10) = false)
  have hb : bad.card = 1324 := wave_positions
  have hprod : ((Finset.range copies) ×ˢ bad).card = copies * 1324 := by
    rw [Finset.card_product, Finset.card_range, hb]
  rw [← hprod]
  refine Finset.card_bij (fun i _ => (i/2752, i%2752)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    rw [wave_window h i hi'] at he
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), he⟩⟩
  · intro i _ j _ e
    simp only [Prod.mk.injEq] at e
    omega
  · rintro ⟨j,k⟩ hjk
    obtain ⟨hj,hk⟩ := Finset.mem_product.mp hjk
    obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have hi : j*2752+k < copies*2752 := by omega
    refine ⟨j*2752+k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, ?_⟩
    · rw [wave_window h _ hi, show (j*2752+k)%2752 = k by omega]
      exact he
    · simp only [Prod.mk.injEq]
      omega

end Langton.Markers
