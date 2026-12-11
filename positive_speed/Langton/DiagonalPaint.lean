import Langton.DiagonalTurn

/-!
# Weighted turn imbalance along a signed diagonal

The heading alternates axes and every move changes checkerboard colour.
Consequently each square has one fixed incoming axis throughout the run.
A white read and a black read on this axis contribute opposite tilts.
The accumulated contribution of a cell is exactly the signed difference
of its final and initial paint.
-/
namespace Langton.Diagonal

open Finset

/-- A turn keeps the sign of the diagonal velocity (+1) or reverses it (−1). -/
def tilt (a b : ℤ) (s : State) : ℝ :=
  if up a b s.dir == up a b (step s).dir then 1 else -1

private def horizontal : Dir → Bool
  | .east | .west => true
  | .north | .south => false

private def evenCell (p : Point) : Bool := decide ((p.1 + p.2) % 2 = 0)

private def phase (s : State) : Bool := evenCell s.pos != horizontal s.dir

private theorem change_colour (p : Point) (d : Dir) :
    evenCell (p + vec d) = !evenCell p := by
  cases d <;> simp only [evenCell,vec,Prod.fst_add,Prod.snd_add,← decide_not,decide_eq_decide] <;>
    omega

private theorem phase_step (s : State) : phase (step s) = phase s := by
  have axes (ink d) : horizontal (turn ink d) = !horizontal d := by
    cases ink <;> cases d <;> rfl
  simp only [phase,step,change_colour,axes]
  cases evenCell s.pos <;> cases horizontal s.dir <;> rfl

private theorem fixed_phase (s : State) (n : ℕ) : phase (run s n) = phase s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,phase_step,ih]

private def signAt (a b : ℤ) (q : Bool) (p : Point) : ℝ :=
  if (q == evenCell p) == (a == b) then 1 else -1

private def ink (a b : ℤ) (s : State) (p : Point) : ℝ :=
  if s.board p then signAt a b (phase s) p else 0

variable {a b : ℤ}

private theorem at_read (hs : Sign a b) (s : State) :
    ink a b (step s) s.pos - ink a b s s.pos = tilt a b s := by
  have direction : tilt a b s =
      if (horizontal s.dir == (a == b)) == s.board s.pos then 1 else -1 := by
    unfold tilt
    rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> cases hd : s.dir <;> cases hi : s.board s.pos <;>
      simp only [step,hd,hi] <;> rfl
  rw [direction]
  simp only [ink,phase_step]
  cases hp : evenCell s.pos <;> cases hd : horizontal s.dir <;> cases he : (a == b) <;>
    cases hi : s.board s.pos <;> norm_num [step,phase,signAt,hp,hd,hi,he]

private theorem unchanged (a b : ℤ) (s : State) (p : Point) (hp : p ≠ s.pos) :
    ink a b (step s) p = ink a b s p := by
  simp only [ink,phase_step]
  simp only [step,if_neg hp]

private theorem paint_step (hs : Sign a b) (f : Point → ℝ) (B : Finset Point) (s : State) :
    (∑ p ∈ B, f p * ink a b (step s) p) - (∑ p ∈ B, f p * ink a b s p) =
      if s.pos ∈ B then f s.pos * tilt a b s else 0 := by
  rw [← sum_sub_distrib]
  by_cases h : s.pos ∈ B
  · rw [if_pos h,sum_eq_single_of_mem s.pos h]
    · rw [← mul_sub,at_read hs]
    · intro p _ hp
      rw [unchanged a b s p hp,sub_self]
  · rw [if_neg h]
    apply sum_eq_zero
    intro p hp
    have ne : p ≠ s.pos := fun e => h (e ▸ hp)
    rw [unchanged a b s p ne,sub_self]

private theorem paint_run (hs : Sign a b) (f : Point → ℝ) (B : Finset Point)
    (s : State) (n : ℕ) :
    (∑ i ∈ range n, if (run s i).pos ∈ B then f (run s i).pos * tilt a b (run s i) else 0)
      = (∑ p ∈ B, f p * ink a b (run s n) p) - (∑ p ∈ B, f p * ink a b s p) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [sum_range_succ,ih,← paint_step hs f B (run s n),run]
    ring

/-- Local form. The run may enter and leave B any number of times. -/
theorem tilt_bound_on (hs : Sign a b) (f : Point → ℝ) (B : Finset Point)
    (s : State) (n : ℕ) :
    |∑ i ∈ range n, if (run s i).pos ∈ B then f (run s i).pos * tilt a b (run s i) else 0|
      ≤ ∑ p ∈ B, |f p| := by
  rw [paint_run hs,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro p _
  rw [← mul_sub,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  simp only [ink,fixed_phase]
  cases (run s n).board p <;> cases s.board p <;> simp [signAt] <;> split <;> norm_num

theorem tilt_bound (hs : Sign a b) (f : Point → ℝ) (B : Finset Point)
    (s : State) (n : ℕ) (inside : ∀ i < n, (run s i).pos ∈ B) :
    |∑ i ∈ range n, f (run s i).pos * tilt a b (run s i)| ≤ ∑ p ∈ B, |f p| := by
  refine le_trans (le_of_eq (congrArg abs ?_)) (tilt_bound_on hs f B s n)
  apply sum_congr rfl
  intro i hi
  rw [if_pos (inside i (mem_range.mp hi))]

end Langton.Diagonal
