import ShortestHighway.Basic
import UnitDiagonal
import PeriodicWordSmall

/-!
The cited development supplies the all-period unit-diagonal exclusion. The
bridge below proves equality of the two step maps, their iterates, and the
translation condition. The dependency is pinned in the Lake manifest.
-/

namespace Highway

private def toPriorDir : Dir → LangtonsAnt.Direction
  | .north => .north | .east => .east | .south => .south | .west => .west

def toPrior (s : State) : LangtonsAnt.State :=
  { pos := s.pos, dir := toPriorDir s.dir, board := s.board }

private theorem toPrior_step (s : State) :
    toPrior (step s) = LangtonsAnt.step (toPrior s) := by
  obtain ⟨p, d, board⟩ := s
  cases d <;> cases hb : board p <;>
    simp [toPrior, step, LangtonsAnt.step, hb, Dir.turn, Dir.move, toPriorDir,
      LangtonsAnt.turn, LangtonsAnt.Direction.right, LangtonsAnt.Direction.left,
      LangtonsAnt.move] <;> rfl

theorem toPrior_run (s : State) (n : Nat) :
    LangtonsAnt.run (toPrior s) n = toPrior (run s n) := by
  induction n with
  | zero => rfl
  | succ n hn => rw [LangtonsAnt.run_succ, hn, ← toPrior_step]; rfl

/-- Translation is preserved in the prior formalization at every mature time. -/
theorem toPrior_translates {s : State} {T P : Nat} {v : Pos} (tr : Translates s T P v) :
    LangtonsAnt.HighwayFrom (toPrior s) T P v := by
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [toPrior_run, toPrior_run]
  exact ⟨tr.pos_shift t, congrArg toPriorDir (tr.dir_shift t)⟩

/-- Finite paint precludes every diagonal unit shift, for *any* positive
period and after any finite onset. All four sign choices are included. -/
theorem no_unit_diagonal {s : State} {T P : Nat} {v : Pos}
    (finite : FinitePaint s) (tr : Translates s T P v)
    (hx : v.1 = 1 ∨ v.1 = -1) (hy : v.2 = 1 ∨ v.2 = -1) : False := by
  apply UnitDiagonal.no_unit_diagonal_periodic_tail' (s := toPrior s) (T := T)
    (P := P) (v := v) finite tr.positive ⟨hx, hy⟩
  exact toPrior_translates tr

/-- A kernel-only unconditional period bound from the upstream finite checks. -/
theorem fourteen_le_period {s : State} {T P : Nat} {v : Pos}
    (finite : FinitePaint s) (tr : Translates s T P v) : 14 ≤ P := by
  apply Nat.le_of_not_gt
  intro h
  exact LangtonsAnt.no_periodic_tail_small (s := toPrior s) finite tr.positive
    (by omega) (toPrior_translates tr)

end Highway
