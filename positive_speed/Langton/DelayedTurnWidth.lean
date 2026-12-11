import Langton.StripCounterexample
import Langton.ConfinementLower

namespace Langton

private def baselineCut (j : ℕ) : State := run crossingHighwaySeed (104*j)

private theorem periodOffset_add (a b : ℕ) : periodOffset (a+b) = periodOffset a + periodOffset b :=
  add_nsmul _ _ _

private theorem periodOffset_diagonal (j : ℕ) : diagonal (periodOffset j) = 4*(j : ℤ) := by
  have h := diagonal_add_nsmul (0 : Point) ((2,2) : Point) j
  rw [zero_add] at h
  change diagonal (periodOffset j) = 0+(j : ℤ)*4 at h
  omega

private theorem baseline_pos (j t : ℕ) :
    (run (baselineCut j) t).pos = (run crossingHighwaySeed t).pos + periodOffset j := by
  rw [baselineCut, ← run_add]
  exact translates_pos_offset crossingHighwaySeed_translates j t

private theorem baseline_head (j : ℕ) : (baselineCut j).pos = periodOffset j := by
  have h := baseline_pos j 0
  change (baselineCut j).pos = (0 : Point) + periodOffset j at h
  simpa only [zero_add] using h

private theorem baseline_dir (j : ℕ) : (baselineCut j).dir = .north := by
  unfold baselineCut
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm (104*j) 104, (crossingHighwaySeed_translates.2.2 _).2.1, ih]

private theorem baseline_before_boundary (j t : ℕ) (ht : t < 104*j) :
    diagonal (run crossingHighwaySeed t).pos < 4*(j : ℤ) := by
  have q : t/104 < j := (Nat.div_lt_iff_lt_mul (by decide : 0 < 104)).mpr
    (by simpa only [Nat.mul_comm] using ht)
  have rem : t%104 < 104 := Nat.mod_lt _ (by decide)
  have h := crossingHighwaySeed_first_block_level (t%104) rem
  nth_rw 1 [← Nat.div_add_mod t 104]
  rw [translates_pos_offset crossingHighwaySeed_translates, diagonal_add_nsmul]
  change diagonal (run crossingHighwaySeed (t%104)).pos + ((t/104 : ℕ) : ℤ)*4 <
    4*(j : ℤ)
  omega

private theorem baseline_virgin (j : ℕ) : Virgin diagonalHom (baselineCut j) := by
  intro z hz
  let p := periodOffset j + z
  have hlevel : diagonal p = 4*(j : ℤ) + diagonalHom z := by
    change diagonalHom (periodOffset j + z) = _
    rw [map_add]
    exact congrArg (· + diagonalHom z) (periodOffset_diagonal j)
  have hnot (i : ℕ) (hi : i < 104*j) : (run crossingHighwaySeed i).pos ≠ p := by
    intro h
    have hlt := baseline_before_boundary j i hi
    rw [h, hlevel] at hlt
    omega
  have blank : crossingHighwaySeed.board p = false := by
    have h := crossingHighwaySeed_initial_virgin p (by
      change 0 ≤ diagonal p
      rw [hlevel]
      positivity)
    change crossingHighwaySeed.board ((0 : Point)+p) = false at h
    simpa only [zero_add] using h
  change (baselineCut j).board ((baselineCut j).pos+z) = false
  rw [baseline_head]
  exact (unvisited_colour crossingHighwaySeed p (104*j) hnot).trans blank

private theorem delayedTurn_before (j n : ℕ) (hn : n ≤ 104*j) :
    run (delayedTurnSeed j) n = plantBlack (delayedBlackCell j) (run crossingHighwaySeed n) := by
  apply run_plantBlack
  intro i hi same
  have lt := baseline_before_boundary j i (hi.trans_le hn)
  rw [same] at lt
  have hlevel : diagonal (delayedBlackCell j) = 4*(j : ℤ) + 2 := by
    change diagonalHom (periodOffset j + ((2,0):Point)) = _
    rw [map_add]
    exact congrArg (· + 2) (periodOffset_diagonal j)
  rw [hlevel] at lt
  omega

private theorem delayedTurn_boundary (j : ℕ) :
    run (delayedTurnSeed j) (104*j) = plantBlack (delayedBlackCell j) (baselineCut j) :=
  delayedTurn_before j _ le_rfl

private theorem delayedTurn_head (j : ℕ) :
    (run (delayedTurnSeed j) (104*j)).pos = periodOffset j := by
  rw [delayedTurn_boundary]
  exact baseline_head j

private theorem baseline_relative_pos (j t : ℕ) :
    relPos (baselineCut j) t = relPos crossingHighwaySeed t := by
  unfold relPos
  rw [baseline_pos, baseline_head]
  change (run crossingHighwaySeed t).pos + periodOffset j - periodOffset j =
    (run crossingHighwaySeed t).pos - (0 : Point)
  abel

private theorem reanchor_board {a b c d : State} {i : ℕ} {z p q : Point}
    (same : relInk a i z = relInk b i z)
    (stateA : run a i = c) (stateB : run b i = d)
    (pointA : a.pos+z = p) (pointB : b.pos+z = q) : c.board p = d.board q := by
  unfold relInk at same
  rw [stateA, stateB, pointA, pointB] at same
  exact same

private theorem baseline_board_agrees (k : ℕ) (z : Point)
    (hz : 0 ≤ diagonalHom (periodOffset 2+z)) :
    (baselineCut (k+2)).board (periodOffset (k+2)+z) =
      (baselineCut 2).board (periodOffset 2+z) := by
  let p := periodOffset 2 + z
  have fresh : relInk (baselineCut k) 0 p = relInk crossingHighwaySeed 0 p :=
    (baseline_virgin k p hz).trans (crossingHighwaySeed_initial_virgin p hz).symm
  have eq := relInk_eq_of_history (baselineCut k) crossingHighwaySeed p 208 fresh
    (fun i _ => baseline_relative_pos k i)
  have stepBetween : run (baselineCut k) 208 = baselineCut (k+2) := by
    unfold baselineCut
    rw [← run_add, Nat.mul_add]
  have cutTwo : run crossingHighwaySeed 208 = baselineCut 2 := by
    unfold baselineCut
    rfl
  have headZero : crossingHighwaySeed.pos = 0 := rfl
  have leftArg : (baselineCut k).pos + p = periodOffset (k+2) + z := by
    rw [baseline_head, periodOffset_add]
    dsimp only [p]
    rw [add_assoc]
  have rightArg : crossingHighwaySeed.pos + p = periodOffset 2+z := by
    simp only [headZero, zero_add, p]
  exact reanchor_board eq stepBetween cutTwo leftArg rightArg

/-- If two boards agree at every relative cell that the first ant can read,
the second ant has the same normalized trajectory. -/
theorem forever_prefix_in_region (c d : State) (inside : Point → Prop)
    (hdir : c.dir = d.dir)
    (hboard : ∀ z, inside z → relInk c 0 z = relInk d 0 z)
    (hpath : ∀ n, inside (relPos c n)) : ∀ n, Prefix c d n := by
  intro n
  induction n with
  | zero => exact prefix_of_word c d 0 hdir (fun i hi => by omega)
  | succ n ih =>
    apply ih.extend
    have reads := relInk_eq_of_history c d (relPos c n) n
      (hboard _ (hpath n)) (fun i hi => (ih.1 i hi.le).1)
    rw [read_eq_relInk, read_eq_relInk, ← (ih.1 n le_rfl).1]
    exact reads

private theorem delayedTurn_board (j : ℕ) (z : Point) :
    relInk (run (delayedTurnSeed j) (104*j)) 0 z =
      if z = (2,0) then true else (baselineCut j).board (periodOffset j+z) := by
  have eq : periodOffset j+z = periodOffset j+((2,0):Point) ↔ z = (2,0) :=
    ⟨add_left_cancel, fun h => congrArg (periodOffset j + ·) h⟩
  simp only [relInk, run, delayedTurn_boundary, plantBlack, baseline_head, delayedBlackCell, eq]

private theorem delayedTurn_prefix (k n : ℕ) :
    Prefix (run (delayedTurnSeed 2) (104*2))
      (run (delayedTurnSeed (k+2)) (104*(k+2))) n := by
  let ref := run (delayedTurnSeed 2) (104*2)
  let last := run (delayedTurnSeed (k+2)) (104*(k+2))
  have headDir (j : ℕ) : (run (delayedTurnSeed j) (104*j)).dir = .north :=
    (congrArg State.dir (delayedTurn_boundary j)).trans (baseline_dir j)
  have dir : ref.dir = last.dir := (headDir 2).trans (headDir (k+2)).symm
  apply forever_prefix_in_region ref last (fun z => -8 ≤ diagonalHom z) dir _ _ n
  · intro z hz
    have hlevel : 0 ≤ diagonalHom (periodOffset 2+z) := by
      rw [map_add]
      change (0 : ℤ) ≤ 8 + diagonalHom z
      omega
    dsimp only [ref, last]
    rw [delayedTurn_board, delayedTurn_board, baseline_board_agrees k z hlevel]
  · intro t
    have inFront := delayedTurn_reference_in_front t
    rw [show 208+t = 104*2+t by rfl, run_add] at inFront
    have hq : ref.pos = periodOffset 2 := delayedTurn_head 2
    change (0 : ℤ) ≤ diagonalHom (run ref t).pos at inFront
    change (-8 : ℤ) ≤ diagonalHom (relPos ref t)
    rw [relPos, map_sub, hq]
    change (-8 : ℤ) ≤ diagonalHom (run ref t).pos - 8
    omega

/-- After reaching the marked period, the delayed orbit follows the
reference deflection with the same shift as its incoming highway. -/
theorem delayedTurn_path (k n : ℕ) :
    (run (delayedTurnSeed (k+2)) (104*(k+2)+n)).pos =
      (run (delayedTurnSeed 2) (208+n)).pos + periodOffset k := by
  have same := ((delayedTurn_prefix k n).1 n le_rfl).1.symm
  rw [relPos, relPos, delayedTurn_head, delayedTurn_head, ← run_add, ← run_add] at same
  let realPos := (run (delayedTurnSeed (k+2)) (104*(k+2)+n)).pos
  let fixedPos := (run (delayedTurnSeed 2) (208+n)).pos
  change realPos - periodOffset (k+2) = fixedPos - periodOffset 2 at same
  change realPos = fixedPos + periodOffset k
  calc
    realPos = (realPos - periodOffset (k+2)) + periodOffset (k+2) := by abel
    _ = (fixedPos - periodOffset 2) + periodOffset (k+2) := by rw [same]
    _ = fixedPos + periodOffset k := by rw [periodOffset_add]; abel

private def differenceHom : Point →+ ℤ := AddMonoidHom.snd ℤ ℤ - AddMonoidHom.fst ℤ ℤ

private theorem difference_periodOffset (k : ℕ) : differenceHom (periodOffset k) = 0 := by
  unfold periodOffset
  rw [map_nsmul, show differenceHom (2,2) = 0 by decide, nsmul_zero]

private theorem delayedTurn_outgoing_levels (k l : ℕ) :
    differenceHom ((run (delayedTurnSeed (k+2)) (104*(k+2)+(623+104*l))).pos) =
      differenceHom (run (delayedTurnSeed 2) 831).pos + 4*(l : ℤ) := by
  rw [delayedTurn_path, map_add, difference_periodOffset, add_zero]
  have times : 208+(623+104*l) = 831+(104*l+0) := by omega
  rw [times, run_add, translates_pos_offset delayedTurn_reference_translates, map_add, map_nsmul]
  change differenceHom (run (delayedTurnSeed 2) 831).pos + l • (4 : ℤ) = _
  rw [nsmul_eq_mul, mul_comm (l : ℤ)]

/-- A strip using either diagonal, with the stated half-width. -/
def FitsDiagonalStrip (c : State) (w : ℕ) : Prop :=
  (∃ s : ℤ, ∀ t, (diagonal (run c t).pos - s).natAbs ≤ w) ∨
    (∃ s : ℤ, ∀ t, ((run c t).pos.1 - (run c t).pos.2 - s).natAbs ≤ w)

private theorem decreasing_progression_cannot_fit (base center : ℤ) (w : ℕ)
    (bounded : ∀ l : ℕ, (-(base + 4*(l : ℤ))-center).natAbs ≤ w) : False := by
  let l := w+(base+center).natAbs+1
  have upper := ((natAbs_le_iff_bounds _ _).mp (bounded l)).1
  have startBound := ((natAbs_le_iff_bounds _ _).mp
    (le_rfl : (base+center).natAbs ≤ (base+center).natAbs)).1
  dsimp only [l] at upper
  omega

private theorem neg_difference (p : Point) : -differenceHom p = p.1-p.2 := by
  change -(p.2-p.1) = p.1-p.2
  ring

private theorem diagonal_add (p q : Point) : diagonal (p+q) = diagonal p + diagonal q :=
  map_add diagonalHom p q

private theorem delayedTurn_low (k : ℕ) :
    diagonal (run (delayedTurnSeed (k+2)) 54).pos = -6 := by
  rw [delayedTurn_before _ _ (by omega)]
  exact crossingHighwaySeed_low

private theorem delayedTurn_peak (k : ℕ) :
    diagonal (run (delayedTurnSeed (k+2)) (104*(k+2)+545)).pos = 4*(k : ℤ)+19 := by
  rw [delayedTurn_path, diagonal_add, delayedTurn_reference_peak, periodOffset_diagonal, add_comm]

private theorem delayedTurn_range (k t : ℕ) :
    -6 ≤ diagonal (run (delayedTurnSeed (k+2)) t).pos ∧
    diagonal (run (delayedTurnSeed (k+2)) t).pos ≤ 4*(k : ℤ)+19 := by
  by_cases ht : t < 104*(k+2)
  · rw [delayedTurn_before _ _ ht.le]
    change -6 ≤ diagonal (run crossingHighwaySeed t).pos ∧
      diagonal (run crossingHighwaySeed t).pos ≤ _
    have bound := baseline_before_boundary _ _ ht
    have low := crossingHighwaySeed_first_block_lower (t%104) (Nat.mod_lt _ (by decide))
    refine ⟨?_, by omega⟩
    nth_rw 1 [← Nat.div_add_mod t 104]
    rw [translates_pos_offset crossingHighwaySeed_translates, diagonal_add_nsmul]
    change -6 ≤ diagonal (run crossingHighwaySeed (t%104)).pos + ((t/104 : ℕ) : ℤ)*4
    omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
    rw [delayedTurn_path, diagonal_add, periodOffset_diagonal]
    have lo := delayedTurn_reference_in_front n
    have hi := delayedTurn_reference_upper n
    omega

/-- The full orbit spans levels −6 through 4j+11 in the only possible
orientation. An integer centre 2j+2 attains half-width 2j+9, with j = k+2. -/
theorem delayedTurn_strip_width_iff (k w : ℕ) :
    FitsDiagonalStrip (delayedTurnSeed (k+2)) w ↔ 2*(k+2)+9 ≤ w := by
  constructor
  · rintro (⟨s, h⟩ | ⟨s, h⟩)
    · have first := h 54
      have later := h (104*(k+2)+545)
      rw [delayedTurn_low] at first
      rw [delayedTurn_peak] at later
      have a := (natAbs_le_iff_bounds _ _).mp first
      have b := (natAbs_le_iff_bounds _ _).mp later
      omega
    · exfalso
      apply decreasing_progression_cannot_fit (differenceHom (run (delayedTurnSeed 2) 831).pos) s w
      intro l
      rw [← delayedTurn_outgoing_levels k l, neg_difference]
      exact h (104*(k+2)+(623+104*l))
  · intro hw
    refine Or.inl ⟨2*(k : ℤ)+6, fun t => ?_⟩
    apply (natAbs_le_iff_bounds _ _).mpr
    have range := delayedTurn_range k t
    omega

theorem delayedTurn_strip_width_lower_bound (k w : ℕ)
    (fits : FitsDiagonalStrip (delayedTurnSeed (k+2)) w) : 2*(k+2) ≤ w := by
  have exactBound := (delayedTurn_strip_width_iff k w).mp fits
  omega

/-- No width works uniformly even for seeds with at most sixteen black
cells. A longer incoming highway forces a wider strip in the outgoing
direction, and the outgoing highway rules out the other direction. -/
theorem no_uniform_diagonal_strip_width_sixteen (w : ℕ) :
    ∃ c : State, (∃ cells : Finset Point, cells.card ≤ 16 ∧
      ∀ p, c.board p = true ↔ p ∈ cells) ∧ ¬ FitsDiagonalStrip c w := by
  refine ⟨delayedTurnSeed (w+2), delayedTurnSeed_support (w+2), ?_⟩
  intro fits
  have tooWide := delayedTurn_strip_width_lower_bound w w fits
  omega

/-- Every member of the delayed-turn family does fit a seed-dependent
strip in its final direction. -/
theorem delayedTurnSeed_fits_diagonal_strip (k : ℕ) :
    ∃ w, FitsDiagonalStrip (delayedTurnSeed (k+2)) w := by
  exact ⟨_, (delayedTurn_strip_width_iff k _).mpr le_rfl⟩

end Langton
