import TwoBlack.Highway
import ShortestHighway.Equality

namespace TwoBlack

/-- Both grids use x increasing east and y increasing north. -/
def Pt.toHighway (p : Pt) : Highway.Pos := (p.x, p.y)

def Dir.toHighway : Dir → Highway.Dir
  | .N => .north | .E => .east | .S => .south | .W => .west

def State.toHighway (s : State) : Highway.State :=
  ⟨s.pos.toHighway, s.dir.toHighway, fun p => s.black ⟨p.1, p.2⟩⟩

private theorem toHighway_turn (d : Dir) (b : Bool) :
    (turn b d).toHighway = d.toHighway.turn b := by cases d <;> cases b <;> rfl

private theorem toHighway_move (d : Dir) (p : Pt) :
    (p + d.vec).toHighway = d.toHighway.move p.toHighway := by
  cases d <;> apply Prod.ext <;> simp [Pt.toHighway, Dir.vec, Dir.toHighway, Highway.Dir.move] <;> omega

/-- The whole board, arrival heading and position commute with one update. -/
theorem toHighway_step (s : State) : (step s).toHighway = Highway.step s.toHighway := by
  have turnEq := toHighway_turn s.dir (s.black s.pos)
  unfold State.toHighway Highway.step step
  simp only [toHighway_move]
  rw [turnEq]
  congr 1
  funext p
  have eq : (⟨p.1,p.2⟩ : Pt) = s.pos ↔ p = s.pos.toHighway := by
    rw [Pt.ext_iff', Prod.ext_iff]; rfl
  simp only [eq]

theorem toHighway_run (s : State) (n : Nat) :
    (run n s).toHighway = Highway.run s.toHighway n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, toHighway_step, ih]; rfl

/-- The original block-and-phase relation implies the sliding-window
translation relation at the identical onset and displacement. -/
theorem translates_from_permanent {s : State} {o : Nat}
    (h : PermanentP104 (run o s)) :
    ∃ v, StdDrift v ∧ Highway.Translates s.toHighway o 104 v.toHighway := by
  obtain ⟨v, hv, repeatObs⟩ := h
  have adjacent (t : Nat) :
      observe (run (t+104) (run o s)) = (observe (run t (run o s))).shift v := by
    let c := t / 104
    let p := t % 104
    have hp : p < 104 := Nat.mod_lt _ (by decide)
    have h0 := repeatObs c p hp
    have h1 := repeatObs (c+1) p hp
    have time0 : c*104+p=t := by dsimp [c,p]; omega
    have time1 : (c+1)*104+p=t+104 := by omega
    rw [time0] at h0
    rw [time1] at h1
    rw [h0, h1, Obs.shift_shift]
    congr 1
    apply Pt.ext' <;> simp [Int.add_mul]
  refine ⟨v,hv,⟨by decide, ?_, ?_, ?_⟩⟩
  · rcases hv with h|h|h|h <;> subst v <;> decide
  · intro t
    rw [Nat.add_assoc, ← toHighway_run, ← toHighway_run, run_add o (t+104), run_add o t]
    have hpos := congrArg (fun (ob : Obs) => ob.pos.toHighway) (adjacent t)
    exact hpos
  · intro t
    rw [Nat.add_assoc, ← toHighway_run, ← toHighway_run, run_add o (t+104), run_add o t]
    have hdir := congrArg (fun (ob : Obs) => ob.dir.toHighway) (adjacent t)
    simpa only [State.toHighway, observe, Obs.shift] using hdir

/-- A single placement and proper rotation of a single phase reproduce the
actual positions, arrival headings and colours read at every subsequent time. -/
def ExactStandardFrom (s : State) (o : Nat) : Prop :=
  ∃ (phase : Fin 104) (r : Highway.Rotation) (offset : Highway.Pos), ∀ n,
    let actual := run (o+n) s
    let ref := Highway.run Highway.standardSeed (phase.val+n)
    actual.pos.toHighway = Highway.placed r offset ref.pos ∧
      actual.dir.toHighway = r.dir ref.dir ∧ actual.black actual.pos = ref.board ref.pos

private theorem turn_injective (d : Highway.Dir) (a b : Bool) (h : d.turn a = d.turn b) : a=b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

/-- Two successive headings determine the read bit; rotations preserve both
turns. Thus the same phase supplied by the classification also matches colours. -/
theorem exact_of_standardFrom {s : State} {o : Nat} (h : Highway.StandardFrom s.toHighway o) :
    ExactStandardFrom s o := by
  obtain ⟨phase, r, offset, hpose⟩ := h
  refine ⟨phase, r, offset, fun n => ?_⟩
  have atTime := hpose n
  have next := (hpose (n+1)).2
  have posEq := atTime.1
  have dirEq := atTime.2
  rw [← toHighway_run] at posEq dirEq
  refine ⟨posEq, dirEq, ?_⟩
  rw [← Nat.add_assoc, ← Nat.add_assoc] at next
  change (((Highway.run s.toHighway (o+n)).dir).turn
      (Highway.WordCriterion.readAt s.toHighway (o+n))) =
    r.dir (((Highway.run Highway.standardSeed (phase.val+n)).dir).turn
      (Highway.WordCriterion.readAt Highway.standardSeed (phase.val+n))) at next
  rw [atTime.2, ← Highway.turn_rot] at next
  have readEq := turn_injective _ _ _ next
  unfold Highway.WordCriterion.readAt at readEq
  rw [← toHighway_run] at readEq
  exact readEq

end TwoBlack
