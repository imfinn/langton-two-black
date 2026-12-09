import Langton.MarkersBitset

/-!
Completeness of the dictionary even at shorter lengths. We first tabulate
all cyclic factors through length ten. Each of the 2,047 binary words in
that length range is tested for minimal absence and physical realizability.
-/

namespace Langton.Markers

open Census

private def shortFactors := (List.range 11).flatMap fun n =>
  (List.range 104).map fun k => window standardBit k n

private def shortWords := (List.range 11).flatMap allWords

private def shortFlags : ℕ := 0x12004000000020400001000000202080010041010000000003300000100000408000800400000010000200200010200000008000000004fc500000000014200000000001120424000004001002002000000000001000200008800001800000141800810010000000100a004001882410001042069901200000000000001420001200400112042440000500100220208001004101100020000bb00001900000549800810410000010100a0060019824100010c206990124fc50000001901420549a00c10512042450100f007003b824900110c307990124fc5bb0007193bc24d49b10c3079b0524fc5bbf03779bbd24fcdbbfc7ffdbbfefffffffe

private def present (w : List Bool) := shortFlags.testBit (code w)

private def candidate (w : List Bool) :=
  !present w && present w.dropLast && present w.tail && physical w

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem short_check : flags shortFactors = shortFlags := by decide +kernel

private theorem exact_list : shortWords.filter candidate = dictionary := by decide +kernel

end

theorem onHighway_iff (w : List Bool) :
    onHighway w = true ↔ ∃ k < 104, window standardBit k w.length = w := by
  simp only [onHighway, List.contains_iff_mem, List.mem_map, List.mem_range]

private theorem present_eq {w : List Bool} (h : w.length ≤ 10) : present w = onHighway w := by
  apply Bool.eq_iff_iff.mpr
  rw [present, ← short_check, flag_iff, onHighway_iff]
  simp only [shortFactors, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, _, k, hk, rfl⟩
    exact ⟨k, hk, by rw [window_length]⟩
  · exact fun he => ⟨w.length, by omega, he⟩

private theorem short_iff (w : List Bool) : w ∈ shortWords ↔ w.length ≤ 10 := by
  simp only [shortWords, List.mem_flatMap, List.mem_range, mem_allWords]
  constructor
  · rintro ⟨n, hn, he⟩; omega
  · exact fun h => ⟨_, Nat.lt_succ_of_le h, rfl⟩

/-- No other physically realizable minimal forbidden word has length at most ten.
For a minimal forbidden word removing either end restores legal occurrence. -/
theorem dictionary_iff (w : List Bool) :
    w ∈ dictionary ↔ w.length ≤ 10 ∧ physical w = true ∧ onHighway w = false ∧
      onHighway w.dropLast = true ∧ onHighway w.tail = true := by
  rw [← exact_list, List.mem_filter, short_iff]
  apply and_congr_right
  intro h
  have hd : w.dropLast.length ≤ 10 := by rw [List.length_dropLast]; omega
  have ht : w.tail.length ≤ 10 := by rw [List.length_tail]; omega
  simp only [candidate, present_eq h, present_eq hd, present_eq ht, Bool.and_eq_true,
             Bool.not_eq_true']
  tauto

theorem onHighway_of_infix {u w : List Bool} (hu : u <:+: w) (hw : onHighway w = true) :
    onHighway u = true := by
  obtain ⟨t, _, he⟩ := (onHighway_iff w).mp hw
  rw [← he] at hu
  obtain ⟨k, _, hk⟩ := (infix_window_iff ..).mp hu
  apply (onHighway_iff u).mpr
  refine ⟨(t+k)%104, by omega, Eq.trans (window_congr ?_) hk⟩
  intro i _
  simp only [standardBit, Nat.mod_add_mod]

theorem physical_of_infix {u w : List Bool} (hu : u <:+: w) (hw : physical w = true) :
    physical u = true := by
  obtain ⟨s, _, he⟩ := (physical_iff w).mp hw
  rw [← he] at hu
  obtain ⟨k, _, hk⟩ := (infix_window_iff ..).mp hu
  rw [← hk]
  exact physical_of_read ..

/-- Equivalent formulation quantifying over *all* proper contiguous factors. -/
theorem dictionary_minimal (w : List Bool) :
    w ∈ dictionary ↔ w.length ≤ 10 ∧ physical w = true ∧ onHighway w = false ∧
      ∀ u : List Bool, u <:+: w → u.length < w.length → onHighway u = true := by
  rw [dictionary_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ha => ?_
  constructor
  · rintro ⟨hd,ht⟩ u ⟨a,b,rfl⟩ hlt
    cases a with
    | cons x a => exact onHighway_of_infix (List.infix_append a u b) ht
    | nil =>
      cases b with
      | nil => simp at hlt
      | cons x b =>
        rw [List.dropLast_append_cons] at hd
        exact onHighway_of_infix (List.infix_append [] u _) hd
  · intro hall
    have hpos : 0 < w.length := by
      by_contra! he
      have e : w = [] := List.length_eq_zero_iff.mp (by omega)
      rw [e] at ha
      exact Bool.false_ne_true (ha.symm.trans (by decide))
    exact ⟨hall _ (List.dropLast_prefix w).isInfix (by rw [List.length_dropLast]; omega),
      hall _ (List.tail_suffix w).isInfix (by rw [List.length_tail]; omega)⟩

private theorem contains_minimal (w : List Bool) (hw : w.length ≤ 10)
    (hp : physical w = true) (ha : onHighway w = false) :
    ∃ m ∈ dictionary, m <:+: w := by
  by_cases h : ∀ u : List Bool, u <:+: w → u.length < w.length → onHighway u = true
  · exact ⟨w, (dictionary_minimal w).mpr ⟨hw,hp,ha,h⟩, List.infix_refl _⟩
  · push_neg at h
    obtain ⟨u, hu, hs, he⟩ := h
    obtain ⟨m, hm, hmu⟩ := contains_minimal u (by omega) (physical_of_infix hu hp)
      (Bool.eq_false_iff.mpr he)
    exact ⟨m, hm, hmu.trans hu⟩
termination_by w.length

/-- The ten-window test also works without extension for all shorter physical words. -/
theorem short_criterion {w : List Bool} (hw : w.length ≤ 10) (hp : physical w = true) :
    onHighway w = false ↔ ∃ m ∈ dictionary, m <:+: w := by
  refine ⟨contains_minimal w hw hp, ?_⟩
  rintro ⟨m, hm, hmw⟩
  apply Bool.eq_false_iff.mpr
  intro he
  exact Bool.false_ne_true ((marker_properties hm).2.2.1.symm.trans (onHighway_of_infix hmw he))

end Langton.Markers
