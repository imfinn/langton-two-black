import Langton.TileSweeps

/-!
# The two arms of the quadratic five-row witness

The original 5 × (4k+2) construction is rotated by a quarter turn. Its two
arms reuse the reflectors of the square-board tile. The center consists of
two columns which send the ant out to each arm in turn and reset every time.
The turns below are actual turns on the plane, including at each join.
-/

namespace Langton.Tile.Arms

def West (u : Word) (t : ℕ) (v : Word) : Prop :=
  Pass u (u.length-1) 2 .west t v u.length 1 .east

def East (u : Word) (t : ℕ) (v : Word) : Prop :=
  Pass u 0 1 .east t v (-1) 2 .west

variable {u v w : Word} {t s n : ℕ}

/-- Out and back through j blocks to the east of the left cap. -/
theorem extendWest (p : West u t v) (j : ℕ) :
    West (u ++ rep X' j) (t+8*j) (v ++ rep X' j) := by
  unfold West at *
  have a := (westward moveX' X'len j).padL u
  have b := p.padR (rep Y' j)
  have d := (eastward moveY' X'len j).padL v
  have m := (a.join b rfl (by omega)).join d rfl (by rw [p.len, add_zero])
  exact m.shape rfl (by simp; omega) (by omega) rfl (by simp [p.len]; omega)

/-- Out and back through j blocks to the west of the right cap. -/
theorem extendEast (p : East u t v) (j : ℕ) :
    East (rep X j ++ u) (t+8*j) (rep X j ++ v) := by
  unfold East at *
  have a := (eastward moveX Ylen j).padR u
  have b := p.padL (rep Y j)
  have d := (westward moveY Ylen j).padR v
  have m := (a.join b rfl (by simp; omega)).join d rfl (by simp; omega)
  exact m.shape rfl rfl (by omega) rfl rfl

/-- Each visit to the right arm traverses the same two extra columns twice. -/
theorem rightDoor (p : East u t v) :
    East (Y' ++ u) (t+8) (Y' ++ v) := by
  unfold East at *
  have a := moveY'.padR u
  have b := p.padL X'
  have d := moveX'.padR v
  have m := (a.join b rfl (by norm_num)).join d rfl (by norm_num)
  exact m.shape rfl rfl (by omega) rfl rfl

theorem throughWest : Pass [4,4] 1 2 .west 4 [2,2] (-1) 2 .west := by
  apply sound
  decide +kernel

theorem throughEast : Pass [2,2] 0 1 .east 4 [4,4] 2 1 .east := by
  apply sound
  decide +kernel

def pair (u w : Word) : Word := u ++ [4,4] ++ w

/-- The two literal middle crossings make a complete circuit from two calls. -/
theorem circuit {z : Word} (l : West u t v) (r : East w s z) :
    Pass (pair u w) (u.length+1) 2 .west (8+t+s)
      (pair v z) (v.length+1) 2 .west := by
  unfold West at l
  unfold East at r
  have a := (throughWest.padL u).padR w
  have b := l.padR ([2,2] ++ w)
  have d := (throughEast.padL v).padR w
  have e := r.padL (v ++ [4,4])
  have ab := a.join b (by simp [List.append_assoc]) (by omega)
  have abd := ab.join d (by simp [List.append_assoc]) (by rw [l.len, add_zero])
  have m := abd.join e rfl (by simp)
  exact m.shape rfl rfl (by omega) rfl (by simp; omega)

/-- A finite chronological list of calls on a single arm, indexed by
the number of calls, their sum of durations and the initial and final words. -/
inductive Calls (P : Word → ℕ → Word → Prop) : ℕ → ℕ → Word → Word → Prop where
  | nil (u : Word) : Calls P 0 0 u u
  | cons {u v w : Word} {n t s : ℕ} (p : P u t v) (q : Calls P n s v w) :
      Calls P (n+1) (t+s) u w

/-- Interleave two equally long call lists in the actual two-arm board. -/
theorem interleave {z : Word} (l : Calls West n t u v) (r : Calls East n s w z) :
    Pass (pair u w) (u.length+1) 2 .west (8*n+t+s)
      (pair v z) (v.length+1) 2 .west := by
  induction l generalizing s w with
  | nil u =>
    cases r
    exact idle _ _ _ _
  | cons p q ih =>
    cases r with
    | cons h k =>
      exact ((circuit p h).trans (ih k)).shape rfl rfl (by omega) rfl rfl

end Langton.Tile.Arms
