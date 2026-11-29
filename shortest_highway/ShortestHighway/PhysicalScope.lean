import ShortestHighway.WordCriterion
import BlankHighway

/-! Links the canonical fourteen-cell witness with the classical blank-board highway
and shows that a translating position sequence supplies the heading hypothesis. -/

namespace Highway

/-- Empty initial board with northward initial heading. -/
def blankStart : State := ⟨(0,0), .north, fun _ => false⟩

theorem blankStart_finite : FinitePaint blankStart := by
  exact ⟨[], fun p h => Bool.noConfusion h⟩

private theorem toPrior_dir_injective {a b : State}
    (h : (toPrior a).dir = (toPrior b).dir) : a.dir = b.dir := by
  cases a with | mk _ d _ =>
    cases b with | mk _ e _ =>
      cases d <;> cases e <;> first | rfl | contradiction

theorem blankStart_translates : Translates blankStart 12080 104 (-2,-2) := by
  have same : toPrior blankStart = LangtonsAnt.blank := rfl
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro t
    have h := (LangtonsAnt.blank_highway (12080+t) (by omega)).1
    rw [←same,toPrior_run,toPrior_run] at h
    exact h
  · intro t
    have h := (LangtonsAnt.blank_highway (12080+t) (by omega)).2
    rw [←same,toPrior_run,toPrior_run] at h
    exact toPrior_dir_injective h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_blank_phase (i : Fin 104) :
    LangtonsAnt.certifiedColor ((102+i.val)%104) = WordCriterion.readAt standardSeed i.val :=
  (by decide +kernel : ∀ j : Fin 104,
    LangtonsAnt.certifiedColor ((102+j.val)%104) = WordCriterion.readAt standardSeed j.val) i

/-- The chosen fourteen-cell reference describes exactly the eventual motion
of the ant from the empty board, up to phase, translation and proper rotation. -/
theorem blankStart_standard : Standard blankStart := by
  apply (WordCriterion.matches_iff_standard blankStart_translates).mp
  apply List.any_eq_true.mpr
  refine ⟨102,List.mem_range.mpr (by decide),List.all_eq_true.mpr ?_⟩
  intro j hj
  apply beq_iff_eq.mpr
  apply Eq.trans _ (certified_blank_phase ⟨j,List.mem_range.mp hj⟩)
  let i := (102+j)%104
  have read : LangtonsAnt.readColor (toPrior blankStart) (12080+i) =
      WordCriterion.readAt blankStart (12080+i) := by
    rw [LangtonsAnt.readColor,toPrior_run]; rfl
  change WordCriterion.readAt blankStart (12080+i) = LangtonsAnt.certifiedColor i
  rw [←read]
  change LangtonsAnt.readColor LangtonsAnt.blank (12080+i) = LangtonsAnt.certifiedColor i
  exact (LangtonsAnt.blank_standard.2 i).trans (LangtonsAnt.standardColor_eq_certifiedColor i)


private theorem direction_from_move (d e : Dir) (p v : Pos)
    (same : d.move (add p v) = add (e.move p) v) : d = e := by
  cases d <;> cases e <;> simp [add,Dir.move,Prod.ext_iff] at * <;> omega

/-- Eventual translation of visited positions alone already supplies the
    heading hypothesis after at most one extra transient step. -/
theorem translates_of_positions (s : State) (o P : Nat) (v : Pos)
    (pos : 0<P) (drift : v ≠ (0,0))
    (shift : ∀ t, (run s (o+t+P)).pos = add (run s (o+t)).pos v) :
    Translates s (o+1) P v := by
  refine ⟨pos,drift,?_,?_⟩
  · intro t
    simpa only [Nat.add_assoc,Nat.add_comm 1 t] using shift (t+1)
  · intro t
    have next := shift (t+1)
    rw [show o+(t+1)+P = (o+t+P)+1 by omega, show o+(t+1)=o+t+1 by omega] at next
    change ((run s (o+t+P+1)).dir).move (run s (o+t+P)).pos =
      add (((run s (o+t+1)).dir).move (run s (o+t)).pos) v at next
    rw [shift t] at next
    have hd := direction_from_move _ _ _ _ next
    rw [show o+1+t+P=o+t+P+1 by omega,show o+1+t=o+t+1 by omega]
    exact hd
end Highway
