import ShortestHighway.WordCriterion
import ShortestHighway.OracleBounds

namespace Highway

theorem Translates.later {s o P v} (tr : Translates s o P v) (t : Nat) (h : o ≤ t) :
    Translates s t P v := by
  refine ⟨tr.positive, tr.nonzero, ?_, ?_⟩ <;> intro n
  · simpa only [←Nat.add_assoc,show o+(t-o)=t by omega] using tr.pos_shift (t-o+n)
  · simpa only [←Nat.add_assoc,show o+(t-o)=t by omega] using tr.dir_shift (t-o+n)

namespace Crossing

/-- For a mature translator advancing across the cut, a complete returning
    excursion has strictly fewer than P ticks. This applies to its first
    return to the exterior, regardless of how far the excursion penetrated. -/
theorem return_before_period {s o P v} (tr : Translates s o P v) (a : Dir)
    (forward : 0 < coord a v) (t len : Nat) (c : Int) (ht : o ≤ t)
    (inside : ∀ i < len, c ≤ coord a (run s (t+i)).pos)
    (outside : coord a (run s (t+len)).pos < c) : len < P := by
  apply Nat.lt_of_not_ge
  intro long
  have before := inside (len-P) (by have := tr.positive; omega)
  have sh := (tr.later t ht).pos_shift (len-P)
  rw [show t+(len-P)+P=t+len by omega] at sh
  rw [sh] at outside
  cases a <;> simp only [coord, add, Int.neg_add] at before outside forward <;> omega

end Crossing

namespace WordCriterion

/-- Computable rejection test at the P-th read of a mature excursion.
    Bits at indices ≥P are immaterial. A counterexample to the bound or
    to its equality case has to pass this test at every such block. -/
def competingWord (P : Nat) (bits : Nat → Bool) : Bool :=
  LangtonsAnt.checkConsistentWord P bits &&
    !(decide (P = 104) && matchesWord bits)

theorem actual_competing_word {s o P v} (finite : FinitePaint s) (tr : Translates s o P v)
    (bad : P < 104 ∨ (P = 104 ∧ ¬ Standard s)) (t : Nat) (ht : o ≤ t) :
    competingWord P (fun i => readAt s (t+i)) = true := by
  have trt := tr.later t ht
  have yes := (LangtonsAnt.checkConsistentWord_iff P _).mpr (actual_word_consistent finite trt)
  unfold competingWord
  rw [yes, Bool.true_and]
  rcases bad with lt | ⟨rfl,no⟩
  · simp [show P ≠ 104 by omega]
  · have hm : ¬ matchesWord (fun i => readAt s (t+i)) = true := fun h => no ((matches_iff_standard trt).mp h)
    simp_all

end WordCriterion
end Highway
