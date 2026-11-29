import ShortestHighway.Census.Ends
import ShortestHighway.CenteredTrace

namespace Highway.Census

def pushRead (acc i : Nat) (black : Bool) : Nat := if black then acc ||| (2^i) else acc

def packReads (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => pushRead (packReads w k) k (w k)

theorem packReads_bit (w : Nat → Bool) (k i : Nat) :
    (packReads w k).testBit i = (decide (i<k) && w i) := by
  induction k with
  | zero => simp [packReads]
  | succ k ih =>
    by_cases eq : i=k
    · subst i
      cases h : w k <;> simp [packReads,pushRead,h,ih,Nat.testBit_or]
    · have eq' := Ne.symm eq
      have hl : i<k+1 ↔ i<k := by omega
      cases h : w k <;> simp [packReads,pushRead,h,ih,Nat.testBit_or,eq',hl]

/-- Precisely the finite-excursion coverage needed by the short proof. -/
def PrefixCoverage : Prop :=
  ∀ (k : Nat) (st : State), Crossing.ShortReturns .east 0 1 k (Crossing.masked .east 0 st.board) →
    k+1 ≤ 13 → st.dir = .east → st.pos = (0,0) → (∀ i ≤ 104, 0 ≤ (run st i).pos.1) →
      endsOkay (packReads (WordCriterion.readAt st) 104) = true

theorem shortest_of_prefix_coverage (cover : PrefixCoverage) :
    (∃ s, FinitePaint s ∧ Translates s 0 104 (2,2) ∧ Standard s) ∧
    ∀ (s : State) (o P : Nat) (v : Pos), FinitePaint s → Translates s o P v →
      104 ≤ P ∧ (P=104 → Standard s) := by
  refine ⟨⟨standardSeed,standardSeed_finite,standardSeed_translates,standardSeed_standard⟩,?_⟩
  intro s o P v finite tr
  apply Classical.byContradiction
  intro no
  have bad : P < 104 ∨ (P=104 ∧ ¬Standard s) := by
    by_cases h : P < 104
    · exact Or.inl h
    · by_cases eq : P=104
      · exact Or.inr ⟨eq, fun std => no ⟨by omega,fun _ => std⟩⟩
      · exact False.elim (no ⟨by omega,by omega⟩)
  obtain ⟨bits,candidate,hb⟩ := Crossing.short_candidate_of_bad finite tr bad
  obtain ⟨k,st,history,budget,hd,hp,inside,positive,short,evenP,_,_,_,echo,reads⟩ :=
    Crossing.center_candidate candidate
  have ok := cover _ _ history budget hd hp inside
  let code := packReads (WordCriterion.readAt st) 104
  have bit (i : Nat) (hi : i<104) : code.testBit i = WordCriterion.readAt st i := by
    simp [code,packReads_bit,hi]
  have hfail := endsOkay_excludes (reads := bits) ok positive short evenP
    (fun i hi => (bit _ hi).trans ((echo i hi).trans (bit _ (by omega)).symm))
    (fun i hi => (bit _ (by omega)).trans (reads i hi).symm)
  simp_all

end Highway.Census
