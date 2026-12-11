import Langton.BoardUpperWalk

/-!
Realizing the column automaton on the ant's actual trajectory.
Coordinates agree with the local table where a white read on entry
from the left increases the port. Reversing the long and short axes
together gives the view from the other side of each seam.
-/
namespace Langton.BoardUpper

def project (N : ℕ) (rev : Bool) (x : ℤ) : ℤ :=
  if rev then (N : ℤ) - 1 - x else x

def height (rev : Bool) (y : ℤ) : ℤ :=
  if rev then y else 4 - y

def port (v : ℤ) : Port :=
  if v = 0 then .a else if v = 1 then .b else if v = 2 then .c
  else if v = 3 then .d else .e

theorem index_port {v : ℤ} (h : 0 ≤ v) (h' : v < 5) : index (port v) = v := by
  unfold port
  split_ifs <;> simp only [index] <;> omega

theorem index_inj : Function.Injective index := by
  intro y z h
  cases y <;> cases z <;> simp_all [index]

def column (N : ℕ) (rev : Bool) (s : State) (z : ℤ) : Mask :=
  fun y => s.board (project N rev z, height rev (index y))

theorem column_hit {rev : Bool} {N : ℕ} {s : State} {y : Port}
    (hy : index y = height rev s.pos.2) :
    column N rev s (project N rev s.pos.1) y = s.board s.pos := by
  simp only [column, hy]
  have h : (project N rev (project N rev s.pos.1), height rev (height rev s.pos.2)) =
      s.pos := by
    apply Prod.ext <;> cases rev <;> simp [project, height]
  rw [h]

theorem column_read {rev : Bool} {N : ℕ} {s : State} {y : Port}
    (hy : index y = height rev s.pos.2) (z : ℤ) (u : Port) :
    column N rev (step s) z u =
      if z = project N rev s.pos.1 ∧ u = y then !(column N rev s z u)
      else column N rev s z u := by
  have test : ((project N rev z, height rev (index u)) = s.pos) ↔
      z = project N rev s.pos.1 ∧ u = y := by
    rcases s with ⟨b, ⟨v, w⟩, dir⟩
    rw [← index_inj.eq_iff, hy, Prod.mk.injEq]
    cases rev <;> simp only [project, height, ↓reduceIte, Bool.false_eq_true] <;> omega
  simp only [column, step, test]

def horizontal : Dir → Bool
  | .east | .west => true
  | .north | .south => false

def towards (rev : Bool) (d : Dir) : Bool :=
  if rev then decide (d = .west) else decide (d = .east)

theorem step_axis (s : State) : horizontal (step s).dir = !(horizontal s.dir) := by
  change horizontal (turn (s.board s.pos) s.dir) = _
  cases s.dir <;> cases s.board s.pos <;> rfl

theorem step_v (s : State) (h : horizontal s.dir = true) :
    (step s).pos.1 = s.pos.1 := by
  change (s.pos + vec (turn (s.board s.pos) s.dir)).1 = _
  cases hd : s.dir <;> cases s.board s.pos <;>
    simp [hd, horizontal, turn, right, left, vec] at h ⊢

theorem step_h (N : ℕ) (rev : Bool) (s : State) (h : horizontal s.dir = false) :
    project N rev (step s).pos.1 = project N rev s.pos.1 +
      if towards rev (step s).dir then 1 else -1 := by
  change project N rev (s.pos + vec (turn (s.board s.pos) s.dir)).1 =
    project N rev s.pos.1 + if towards rev (turn (s.board s.pos) s.dir) then 1 else -1
  cases hd : s.dir <;> cases s.board s.pos <;> cases rev <;>
    simp [hd, project, towards, horizontal, turn, right, left, vec] at h ⊢ <;> omega

theorem pair_rule (rev : Bool) (s : State) (h : horizontal s.dir = true) :
    let up := towards rev s.dir != s.board s.pos
    height rev (step s).pos.2 = height rev s.pos.2 + (if up then 1 else -1) ∧
    (up == (step s).board (step s).pos) = towards rev (step (step s)).dir := by
  let r := (step s).board (step s).pos
  change height rev (s.pos + vec (turn (s.board s.pos) s.dir)).2 =
      height rev s.pos.2 + (if (towards rev s.dir != s.board s.pos) then 1 else -1) ∧
    ((towards rev s.dir != s.board s.pos) == r) =
      towards rev (turn r (turn (s.board s.pos) s.dir))
  cases hd : s.dir <;> cases s.board s.pos <;> cases r <;> cases rev <;>
    simp [hd, towards, height, horizontal, turn, right, left, vec] at h ⊢ <;> omega

theorem pair_y (s : State) (h : horizontal s.dir = true) :
    (step (step s)).pos.2 = (step s).pos.2 := by
  have h' : horizontal (step s).dir = false := by rw [step_axis, h]; rfl
  generalize step s = t at h' ⊢
  change (t.pos + vec (turn (t.board t.pos) t.dir)).2 = _
  cases hd : t.dir <;> cases t.board t.pos <;>
    simp [hd, horizontal, turn, right, left, vec] at h' ⊢

theorem pair (N : ℕ) (rev : Bool) (s : State) (h : horizontal s.dir = true)
    (y u : Port) (hy : index y = height rev s.pos.2)
    (hu : index u = height rev (step (step s)).pos.2) :
    let x := project N rev s.pos.1
    let m := column N rev s
    let n := column N rev (step (step s))
    let v := towards rev s.dir
    adjacent (m x) y u v ∧ dep (m x) y u v = towards rev (step (step s)).dir ∧
    n x = toggle (m x) y u ∧ ∀ z, z ≠ x → n z = m z := by
  obtain ⟨hm, hf⟩ := pair_rule rev s h
  rw [pair_y s h] at hu
  have hx := step_v s h
  have near : y ≠ u := by
    intro heq
    rw [heq] at hy
    split at hm <;> omega
  have hm' := column_hit (N := N) hu
  rw [hx, column_read hy] at hm'
  simp only [Ne.symm near, and_false, ↓reduceIte] at hm'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [adjacent, dy, column_hit hy, hy, hu, hm]
  · simp only [dep, dy, column_hit hy, hm', hf]
  · funext p
    simp only [column_read hu, hx, column_read hy, toggle, true_and]
    by_cases hp : p = y
    · simp [hp, near]
    · simp [hp]
  · intro z hz
    funext p
    simp only [column_read hu, hx, column_read hy, hz, false_and, ↓reduceIte]

/-- The interleaved checkerboards are determined by heading and pose. -/
def checker (N : ℕ) (rev : Bool) (s : State) : ℤ :=
  (project N rev s.pos.1 + height rev s.pos.2 + (if horizontal s.dir then 0 else 1)) % 2

theorem checker_step (N : ℕ) (rev : Bool) (s : State) :
    checker N rev (step s) = checker N rev s := by
  rcases s with ⟨B,p,h⟩
  simp only [checker, step]
  cases h <;> cases B p <;> cases rev <;>
    simp [horizontal, turn, vec, right, left, height, project] <;> omega

theorem checker_run (N : ℕ) (rev : Bool) (c : State) (i : ℕ) :
    checker N rev (run c i) = checker N rev c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run, checker_step, ih]

def offset (s : State) : ℕ := if horizontal s.dir then 0 else 1

def sample (s : State) (i : ℕ) : State := run s (2*i - offset s)

theorem sample_next (s : State) (i : ℕ) (hi : offset s ≤ 2*i) :
    sample s (i+1) = step (step (sample s i)) := by
  unfold sample
  rw [show 2*(i+1)-offset s = 2*i-offset s+1+1 by omega, run, run]

theorem offset_le (s : State) : offset s ≤ 1 := by
  unfold offset; split <;> omega

theorem sample_axis (s : State) (i : ℕ) (hi : offset s ≤ 2*i) :
    horizontal (sample s i).dir = true := by
  induction i with
  | zero =>
    simp only [offset, sample, Nat.mul_zero, Nat.zero_sub, run] at *
    split at hi
    · assumption
    · omega
  | succ i ih =>
    by_cases h : offset s ≤ 2*i
    · rw [sample_next s i h, step_axis, step_axis, ih h]
      rfl
    · have : offset s ≤ 1 := offset_le s
      have e : i = 0 := by omega
      subst i
      rw [sample, show 2*(0+1)-offset s = 0+1 by omega, run, run, step_axis]
      unfold offset at h
      cases hs : horizontal s.dir <;> simp [hs] at *

theorem sample_x (s : State) (N : ℕ) (rev : Bool) (i : ℕ) :
    project N rev (sample s (i+1)).pos.1 =
      project N rev (sample s i).pos.1 + if towards rev (sample s (i+1)).dir then 1 else -1 := by
  by_cases h : offset s ≤ 2*i
  · have h' := sample_axis s i h
    rw [sample_next s i h, step_h N rev _ (by rw [step_axis, h']; rfl), step_v _ h']
  · have : offset s ≤ 1 := offset_le s
    have e : i = 0 := by omega
    subst i
    rw [sample, show 2*(0+1)-offset s = 0+1 by omega, run, run, sample,
      show 2*0-offset s = 0 by omega, run]
    apply step_h
    unfold offset at h
    cases hs : horizontal s.dir <;> simp [hs] at *

def Bounded (N : ℕ) (s : State) : Prop :=
  0 ≤ s.pos.1 ∧ s.pos.1 < (N : ℤ) ∧ 0 ≤ s.pos.2 ∧ s.pos.2 < 5

def trackOf (N q : ℕ) (rev : Bool) (s : State)
    (h : ∀ j ≤ q, Bounded N (sample s j)) : Track N q where
  x := fun i => project N rev (sample s i).pos.1
  y := fun i => port (height rev (sample s i).pos.2)
  fwd := fun i => towards rev (sample s i).dir
  mask := fun i => column N rev (sample s i)
  par := fun x => decide ((checker N rev s - x) % 2 = 1)
  bound := by
    intro i hi
    obtain ⟨l, r, _⟩ := h i hi
    unfold project
    split <;> omega
  motion := fun i _ => sample_x s N rev i
  sheet := by
    intro i hi hiq
    obtain ⟨_, _, l, r⟩ := h i hiq
    have H : checker N rev (sample s i) = checker N rev s := checker_run _ _ _ _
    have e := sample_axis s i (by have := offset_le s; omega)
    rw [oddPort_eq, index_port (by unfold height; split <;> omega)
      (by unfold height; split <;> omega), ← H, checker, e]
    simp only [if_true, add_zero, decide_eq_decide]
    omega
  flip := by
    intro z
    simp only [ne_eq, decide_eq_decide]
    omega
  localStep := by
    intro i hi hiq
    have hᵢ : offset s ≤ 2*i := by have := offset_le s; omega
    have portEq (j : ℕ) (hj : j ≤ q) :
        index (port (height rev (sample s j).pos.2)) = height rev (sample s j).pos.2 := by
      obtain ⟨_, _, l, r⟩ := h j hj
      apply index_port <;> unfold height <;> split <;> omega
    have hu := portEq (i+1) hiq
    rw [sample_next s i hᵢ] at hu ⊢
    exact pair N rev (sample s i) (sample_axis s i hᵢ) _ _ (portEq i hiq.le) hu

end Langton.BoardUpper
