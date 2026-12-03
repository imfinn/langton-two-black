import ExactTwoBlack.Models
import TwoBlack.Main
import HighwayCertificate
import ShortestHighway.PhysicalScope

namespace TwoBlack

theorem AtMostTwoBlack.finitePaint {s : State} (h : AtMostTwoBlack s) :
    Highway.FinitePaint s.toHighway := by
  obtain ⟨l, _, board⟩ := h
  refine ⟨l.map Pt.toHighway, fun p hp => ?_⟩
  change s.black ⟨p.1, p.2⟩ = true at hp
  rw [board, contains_iff] at hp
  exact List.mem_map.mpr ⟨⟨p.1, p.2⟩, hp, rfl⟩

/-- Any nominated onset satisfying the two-black project's period-104
certificate is the start of an exact standard phase on a finite board. -/
theorem exact_standard_from_of_permanent {s : State} {o : Nat}
    (finite : Highway.FinitePaint s.toHighway) (h : PermanentP104 (run o s)) :
    ExactStandardFrom s o := by
  obtain ⟨_, _, tr⟩ := translates_from_permanent h
  exact exact_of_standardFrom (Highway.standard_from_of_period_104 finite tr)

/-- Every placement of at most two black cells, with arbitrary starting pose,
eventually follows the exact standard highway. The original certificate and the
positions, headings and read colours of the standard word share one onset. -/
theorem exact_standard_highway (s : State) (h : AtMostTwoBlack s) :
    ∃ o, PermanentP104 (run o s) ∧ ExactStandardFrom s o := by
  obtain ⟨o, hp⟩ := theoremA s h
  exact ⟨o, hp, exact_standard_from_of_permanent h.finitePaint hp⟩

private theorem standard_seed_read (n : Nat) :
    Highway.WordCriterion.readAt Highway.standardSeed n =
      LangtonsAnt.certifiedColor ((102+n)%104) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 104
    · exact (Highway.certified_blank_phase ⟨n, hn⟩).symm
    · have sh := Highway.WordCriterion.period_reads Highway.standardSeed_translates (n-104)
      simp only [Nat.zero_add, show n-104+104 = n by omega] at sh
      rw [sh, ih (n-104) (by omega), show (102+(n-104))%104 = (102+n)%104 by omega]

/-- The certified colour dictionary uses a phase offset of 102 relative to
the fourteen-cell canonical seed. Every read from the nominated onset agrees
with one cyclic shift of the literal 104-bit blank-board word. -/
theorem ExactStandardFrom.certified_reads {s : State} {o : Nat} (h : ExactStandardFrom s o) :
    ∃ phase : Fin 104, ∀ n, (observe (run (o+n) s)).c =
      LangtonsAnt.certifiedColor ((phase.val+n)%104) := by
  obtain ⟨ph, _, _, hobs⟩ := h
  refine ⟨⟨(102+ph.val)%104, Nat.mod_lt _ (by decide)⟩, fun n => ?_⟩
  have eq := (hobs n).2.2
  change (observe (run (o+n) s)).c = Highway.WordCriterion.readAt Highway.standardSeed (ph.val+n) at eq
  rw [eq, standard_seed_read]
  congr 1
  change (102+(ph.val+n))%104 = ((102+ph.val)%104+n)%104
  omega

theorem exact_standard_word (s : State) (h : AtMostTwoBlack s) :
    ∃ o, PermanentP104 (run o s) ∧ ∃ phase : Fin 104, ∀ n,
      (observe (run (o+n) s)).c = LangtonsAnt.certifiedColor ((phase.val+n)%104) := by
  obtain ⟨o, hp, hs⟩ := exact_standard_highway s h
  exact ⟨o, hp, hs.certified_reads⟩

/-- The least positive translating period of this orbit is 104, even when
competing periods are allowed to begin at a different time. -/
theorem least_eventual_translating_period (s : State) (h : AtMostTwoBlack s) :
    (∃ o v, Highway.Translates s.toHighway o 104 v) ∧
    ∀ (o P : Nat) (v : Highway.Pos), Highway.Translates s.toHighway o P v → 104 ≤ P := by
  obtain ⟨o, hp⟩ := theoremA s h
  obtain ⟨v, _, tr⟩ := translates_from_permanent hp
  exact ⟨⟨o,v.toHighway,tr⟩, fun _ _ _ => Highway.translating_period_ge_104 h.finitePaint⟩

end TwoBlack
