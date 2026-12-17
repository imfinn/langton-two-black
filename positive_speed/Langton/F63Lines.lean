import Langton.EscapeClock

/-!
# Alternating paint sums on rows and columns of Langton's ant

A quarter-turn of coordinates gives the column version of each statement.
The board may be infinite. We sum on a finite window containing all visited
abscissas, which suffices to capture the full paint difference.
The alternating sum is an explicit line specialization of the additive-charge
cocycle in A. Jillhewar's *Finite-Support Periodic Highways of Langton's Ant*
(https://github.com/Atharva12456/langtons-ant-highway/blob/main/paper/main.tex).
We work with arbitrary finite orbit segments and give the endpoint corrections
directly. The escape corollaries use the existing formalization of Hao Ke's clock.
-/

namespace Langton.LinePaint

/-- With `col = true` we rotate the picture a quarter-turn to the left. -/
def view (col : Bool) (p : Point) : Point := if col then (-p.2, p.1) else p

def heading (col : Bool) (d : Dir) : Dir := if col then left d else d

def cell (col : Bool) (x r : ℤ) : Point := if col then (r, -x) else (x, r)

def alt (x : ℤ) : ℤ := 1 - 2 * (x % 2)

def bit (b : Bool) : ℤ := if b then 1 else 0

def paint (col : Bool) (U : Finset ℤ) (r : ℤ) (s : State) : ℤ :=
  ∑ x ∈ U, alt x * bit (s.board (cell col x r))

def phase (r : ℤ) (p : Point) (d : Dir) : ℤ :=
  if p.2 > r then 0 else if p.2 < r then 2 else
  match d with
  | .north => 2
  | .south => 0
  | .east => alt p.1
  | .west => -alt p.1

def potential (col : Bool) (r : ℤ) (s : State) : ℤ :=
  phase r (view col s.pos) (heading col s.dir)

private theorem invCell (col : Bool) (x r : ℤ) (p : Point) :
    cell col x r = p ↔ x = (view col p).1 ∧ r = (view col p).2 := by
  cases col <;> simp [cell, view, Prod.ext_iff]; omega

private theorem paint_step (col : Bool) (U : Finset ℤ) (r : ℤ) (s : State)
    (hx : (view col s.pos).1 ∈ U) :
    paint col U r (step s) - paint col U r s =
      if (view col s.pos).2 = r then
        alt (view col s.pos).1 * (if s.board s.pos then -1 else 1) else 0 := by
  unfold paint
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem _ hx]
  · by_cases hr : (view col s.pos).2 = r
    · have e := (invCell col (view col s.pos).1 r s.pos).mpr ⟨rfl, hr.symm⟩
      simp only [step, e, hr, if_pos rfl]
      cases s.board s.pos <;> simp [bit]
    · simp [step, invCell, hr, Ne.symm hr]
  · intro y _ hy
    simp [step, invCell, hy]

set_option maxHeartbeats 1000000 in
private theorem phase_step (r : ℤ) (p : Point) (d : Dir) (b : Bool) :
    Int.ModEq 4
      (if p.2 = r then alt p.1 * (if b then -1 else 1) else 0)
      (phase r (p + vec (turn b d)) (turn b d) - phase r p d) := by
  cases d <;> cases b <;> simp [turn, left, right, vec, phase, alt, Int.ModEq] <;>
    split_ifs <;> omega

private theorem view_step (col : Bool) (p : Point) (d : Dir) (b : Bool) :
    view col (p + vec (turn b d)) = view col p + vec (turn b (heading col d)) ∧
    heading col (turn b d) = turn b (heading col d) := by
  cases col <;> cases b <;> cases d <;>
    simp [view, heading, turn, left, right, vec, Prod.ext_iff] <;> omega

private theorem step_congr (col : Bool) (U : Finset ℤ) (r : ℤ) (s : State)
    (hx : (view col s.pos).1 ∈ U) :
    Int.ModEq 4 (paint col U r (step s) - paint col U r s)
      (potential col r (step s) - potential col r s) := by
  rw [paint_step col U r s hx]
  unfold potential
  simp only [step, (view_step col s.pos s.dir (s.board s.pos)).1,
    (view_step col s.pos s.dir (s.board s.pos)).2]
  exact phase_step r (view col s.pos) (heading col s.dir) (s.board s.pos)

/-- Alternating paint differences equal the difference of endpoint potentials
modulo four, for arbitrary boards and times. -/
theorem line_invariant (col : Bool) (U : Finset ℤ) (r : ℤ) (s : State) (t : ℕ)
    (hu : ∀ i < t, (view col (run s i).pos).1 ∈ U) :
    Int.ModEq 4 (paint col U r (run s t) - paint col U r s)
      (potential col r (run s t) - potential col r s) := by
  induction t with
  | zero => simp [run]
  | succ n ih =>
    have h := (step_congr col U r (run s n) (hu n (by omega))).add
      (ih (fun i hi => hu i (by omega)))
    simpa only [run, sub_add_sub_cancel] using h

def window (col : Bool) (s : State) (t : ℕ) : Finset ℤ :=
  (Finset.range t).image fun i => (view col (run s i).pos).1

/-- Either direction of travel is allowed. -/
def separates (r a b : ℤ) : Prop := (a < r ∧ r < b) ∨ (b < r ∧ r < a)

theorem across_line (col : Bool) (r : ℤ) (s : State) (t : ℕ)
    (hr : separates r (view col s.pos).2 (view col (run s t).pos).2) :
    Int.ModEq 4
      (paint col (window col s t) r (run s t) - paint col (window col s t) r s) 2 := by
  apply (line_invariant col _ r s t (fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)).trans
  unfold potential phase Int.ModEq
  unfold separates at hr
  split_ifs <;> omega

/-- At least two distinct sites of every strictly separating row or column
change color between the endpoints. -/
theorem two_paint_changes (col : Bool) (r : ℤ) (s : State) (t : ℕ)
    (hr : separates r (view col s.pos).2 (view col (run s t).pos).2) :
    ∃ x y : ℤ, x ≠ y ∧
      (run s t).board (cell col x r) ≠ s.board (cell col x r) ∧
      (run s t).board (cell col y r) ≠ s.board (cell col y r) := by
  have h := across_line col r s t hr
  unfold paint Int.ModEq at h
  rw [← Finset.sum_sub_distrib] at h
  have hex : ∃ x ∈ window col s t, (run s t).board (cell col x r) ≠ s.board (cell col x r) := by
    by_contra! hh
    rw [Finset.sum_eq_zero (fun x hx => by rw [hh x hx, sub_self])] at h
    omega
  obtain ⟨x, hx, hne⟩ := hex
  by_contra! hsingle
  rw [Finset.sum_eq_single_of_mem x hx] at h
  · cases b : (run s t).board (cell col x r) <;>
      cases a : s.board (cell col x r) <;> simp [a, b, bit, alt] at h <;> omega
  · intro y _ hy
    rw [hsingle x y (Ne.symm hy) hne, sub_self]

theorem two_row_changes (r : ℤ) (s : State) (t : ℕ)
    (hr : separates r s.pos.2 (run s t).pos.2) :
    ∃ x y : ℤ, x ≠ y ∧
      (run s t).board (x, r) ≠ s.board (x, r) ∧
      (run s t).board (y, r) ≠ s.board (y, r) :=
  two_paint_changes false r s t hr

theorem two_column_changes (r : ℤ) (s : State) (t : ℕ)
    (hr : separates r s.pos.1 (run s t).pos.1) :
    ∃ x y : ℤ, x ≠ y ∧
      (run s t).board (r, x) ≠ s.board (r, x) ∧
      (run s t).board (r, y) ≠ s.board (r, y) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := two_paint_changes true r s t hr
  exact ⟨-x, -y, by omega, hx, hy⟩

private theorem changes_in_direction (s : State) (t : ℕ) (U : Finset Point)
    (hu : ∀ p, (run s t).board p ≠ s.board p → p ∈ U) (col : Bool) :
    2 * (((view col (run s t).pos).2 - (view col s.pos).2).natAbs - 1) ≤ U.card := by
  let a := (view col s.pos).2
  let b := (view col (run s t).pos).2
  let I := Finset.Ioo (min a b) (max a b)
  let F := fun r : ℤ => U.filter (fun p => (view col p).2 = r)
  have dis : (↑I : Set ℤ).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact hij ((Finset.mem_filter.mp hpi).2.symm.trans (Finset.mem_filter.mp hpj).2)
  have many (r : ℤ) (hr : r ∈ I) : 2 ≤ (F r).card := by
    have hs : separates r a b := by
      simp only [I, Finset.mem_Ioo] at hr
      unfold separates
      omega
    obtain ⟨x, y, hxy, hx, hy⟩ := two_paint_changes col r s t hs
    apply Finset.one_lt_card.mpr
    refine ⟨cell col x r, Finset.mem_filter.mpr ⟨hu _ hx, ?_⟩,
      cell col y r, Finset.mem_filter.mpr ⟨hu _ hy, ?_⟩, ?_⟩
    · cases col <;> rfl
    · cases col <;> rfl
    · cases col <;> simp [cell, hxy]
  have hsize : (∑ _r ∈ I, (2 : ℕ)) = 2 * ((b - a).natAbs - 1) := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    unfold I
    rw [Int.card_Ioo]
    omega
  rw [← hsize]
  refine (Finset.sum_le_sum many).trans ?_
  rw [← Finset.card_biUnion dis]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨r, _, h⟩ := Finset.mem_biUnion.mp hp
  exact (Finset.mem_filter.mp h).1

/-- Every finite set covering the paint differences has size at least
twice the sup-norm displacement minus two. -/
theorem displacement_cost (s : State) (t : ℕ) (U : Finset Point)
    (hu : ∀ p, (run s t).board p ≠ s.board p → p ∈ U) :
    2 * (escapeRadius s t - 1) ≤ U.card := by
  have hx := changes_in_direction s t U hu true
  have hy := changes_in_direction s t U hu false
  simp only [escapeRadius, relPos, Prod.fst_sub, Prod.snd_sub, view, if_true,
    Bool.false_eq_true, if_false] at hx hy ⊢
  omega

end Langton.LinePaint
