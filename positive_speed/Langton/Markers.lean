import Langton.MarkersEnumeration
import Langton.MarkersWave

/-!
The 36-word criterion for a defect in any ordinary orbit.  It is local:
the witness must fit inside the ten turns.  Its recurrence version is an
equivalence of infinitary statements and uses no assumption on the seed.
-/

namespace Langton.Markers

lemma infix_window_iff (m : List Bool) (f : ℕ → Bool) (t n : ℕ) :
    m <:+: window f t n ↔
      ∃ k, k + m.length ≤ n ∧ window f (t+k) m.length = m := by
  constructor
  · rintro ⟨a, b, he⟩
    have hlen := congrArg List.length he
    simp only [List.length_append, window_length] at hlen
    refine ⟨a.length, by omega, ?_⟩
    rw [show n = a.length + (m.length + b.length) by omega, window_add,
        window_add f (t+a.length), List.append_assoc] at he
    have e := congrArg (fun u : List Bool => (u.drop a.length).take m.length) he
    dsimp only at e
    rw [List.drop_left, List.take_left, List.drop_left' (window_length ..),
      List.take_left' (window_length ..)] at e
    exact e.symm
  · rintro ⟨k, hk, he⟩
    rw [show n = k + (m.length + (n - (k+m.length))) by omega,
        window_add, window_add f (t+k), he, ← List.append_assoc]
    exact List.infix_append _ _ _

theorem realizableTen_iff (w : List Bool) :
    w ∈ realizableTen ↔ ∃ s : State, FiniteInk s ∧ window (read s) 0 10 = w := by
  rw [realizableTen, List.mem_filter, mem_allWords, physical_iff]
  constructor
  · rintro ⟨hlen, h⟩
    rwa [hlen] at h
  · rintro ⟨s, hs, rfl⟩
    exact ⟨window_length .., s, hs, by rw [window_length]⟩

theorem legal_iff (w : List Bool) :
    legal w = true ↔ ∃ k < 104, window standardBit k 10 = w := by
  simp only [legal, List.contains_iff_mem, standardTens, List.mem_map, List.mem_range]

theorem marker_criterion (s : State) (t : ℕ) :
    legal (window (read s) t 10) = false ↔
      ∃ m ∈ dictionary, ∃ k, k + m.length ≤ 10 ∧ window (read s) (t+k) m.length = m := by
  have mem : window (read s) t 10 ∈ realizableTen :=
    List.mem_filter.mpr ⟨(mem_allWords _ _).mpr (window_length ..), physical_of_read ..⟩
  have he := eq_of_beq (List.all_eq_true.mp ten_check _ mem)
  have hm : legal (window (read s) t 10) = false ↔ hasMarker (window (read s) t 10) = true := by
    rw [he, Bool.not_eq_true']
  rw [hm, hasMarker, List.any_eq_true]
  simp only [decide_eq_true_eq, infix_window_iff]

theorem eventually_legal_iff (s : State) :
    (∃ T, ∀ t ≥ T, legal (window (read s) t 10) = true) ↔
      ∀ m ∈ dictionary, ∃ T, ∀ t ≥ T, window (read s) t m.length ≠ m := by
  constructor
  · rintro ⟨T, hT⟩ m hm
    refine ⟨T, fun t ht hmt => ?_⟩
    have hbad := (marker_criterion s t).mpr
      ⟨m, hm, 0, by simpa using (marker_properties hm).1.2, hmt⟩
    rw [hT t ht] at hbad
    contradiction
  · intro h
    have ev : ∀ᶠ t in Filter.atTop, ∀ m ∈ dictionary, window (read s) t m.length ≠ m :=
      (Filter.eventually_all_finite (List.finite_toSet dictionary)
        (p := fun m t => window (read s) t m.length ≠ m)).mpr
        fun m hm => Filter.eventually_atTop.mpr (h m hm)
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ev
    refine ⟨T, fun t ht => ?_⟩
    by_contra he
    obtain ⟨m, hm, k, _, hk⟩ := (marker_criterion s t).mp (Bool.eq_false_iff.mpr he)
    exact hT (t+k) (by omega) m hm hk

/-- Recurrent ten-turn defects are equivalent to one fixed recurrent marker. -/
theorem recurring_defect_iff (s : State) :
    (∀ T, ∃ t ≥ T, legal (window (read s) t 10) = false) ↔
      ∃ m ∈ dictionary, ∀ T, ∃ t ≥ T, window (read s) t m.length = m := by
  have h := not_congr (eventually_legal_iff s)
  push_neg at h
  simpa only [Bool.eq_false_iff] using h

/-- In particular the number of defect positions is at least the number
of full copies. Distinct starting times count separately, even for overlaps. -/
theorem defect_multiplicity {s : State} {t copies : ℕ} (h : HasWave s t copies) :
    copies ≤ ((Finset.range (t + copies * 2752)).filter
      (fun n => legal (window (read s) n 10) = false)).card := by
  have hm : bits "01010" ∈ dictionary := by decide
  apply le_trans (marker_multiplicity h _ hm)
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn, (marker_criterion s n).mpr ⟨_, hm, 0, by decide, he⟩⟩

end Langton.Markers
