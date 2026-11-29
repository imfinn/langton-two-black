import ShortestHighway.Census.Check
import ShortestHighway.ShortTrace

namespace Highway.Census

/-- A coverage certificate need only place every short half-plane candidate
    in the finite table, with its period and its first P bits. -/
def Covers (rows : List Row) : Prop :=
  ∀ P w, Crossing.ShortCensusCandidate P w →
    ∃ e ∈ rows, e.period = P ∧ ∀ i < P, bits e i = w i

/-- No global nonstandard counterexample survives a complete checked table. -/
theorem minimum_of_cover {rows} (coverage : Covers rows) (checked : rows.all passes = true) :
    ∀ (s : State) (o P : Nat) (v : Pos), FinitePaint s → Translates s o P v →
      104 ≤ P ∧ (P = 104 → Standard s) := by
  intro s o P v finite tr
  apply Classical.byContradiction
  intro no
  have bad : P < 104 ∨ (P = 104 ∧ ¬ Standard s) := by
    by_cases h : P < 104
    · exact Or.inl h
    · by_cases eq : P = 104
      · exact Or.inr ⟨eq, fun hs => no ⟨by omega,fun _ => hs⟩⟩
      · exact False.elim (no ⟨by omega,by omega⟩)
  obtain ⟨w, candidate, hcomp⟩ := Crossing.short_candidate_of_bad finite tr bad
  obtain ⟨e,he, hp, matchBits⟩ := coverage P w candidate
  simp only [WordCriterion.competingWord, Bool.and_eq_true, Bool.not_eq_true'] at hcomp
  have good := (LangtonsAnt.checkConsistentWord_iff P w).mp hcomp.1
  subst P
  have ⟨e104,hm⟩ := passes_sound (List.all_eq_true.mp checked e he)
    (good.congr (fun i hi => (matchBits i hi).symm))
  have same (i : Nat) (hi : i < 104) : bits e i = w i := matchBits i (by omega)
  have hm' := (WordCriterion.matches_congr same).mp hm
  simp [e104,hm'] at hcomp

end Highway.Census
