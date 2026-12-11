import Langton.DiameterComputability

/-! The zero-diameter class reduces to the blank orbit up to a symmetry and at most one update. -/

namespace Langton

private def inReplayBox (p : Point) : Prop := -32 ≤ p.1 ∧ p.1 < 32 ∧ -32 ≤ p.2 ∧ p.2 < 32

private instance (p : Point) : Decidable (inReplayBox p) := by
  unfold inReplayBox
  infer_instance

private def cellIndex (p : Point) : ℕ := (p.1+32).toNat * 64 + (p.2+32).toNat

private theorem cellIndex_inj {p q : Point} (hp : inReplayBox p) (hq : inReplayBox q)
    (eq : cellIndex p = cellIndex q) : p = q := by
  unfold inReplayBox at hp hq
  unfold cellIndex at eq
  apply Prod.ext <;> omega

-- The arithmetic form keeps the closed replay efficient under kernel reduction.
private def readBit (bits i : ℕ) : Bool := decide (bits / 2^i % 2 = 1)

private def flipBit (bits i : ℕ) : ℕ :=
  let pow := 2^i
  let upper := bits / pow
  pow * (2 * (upper / 2) + (1 - upper % 2)) + bits % pow

private theorem readBit_flipBit (bits i j : ℕ) :
    readBit (flipBit bits i) j = if j = i then !(readBit bits j) else readBit bits j := by
  simp only [readBit, ← Nat.testBit_to_div_mod]
  let q := bits / 2^i
  let r := bits % 2^i
  have small : r < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have split : 2^i*q+r = bits := Nat.div_add_mod _ _
  have splitBit : bits.testBit j = (2^i*q+r).testBit j := congrArg (·.testBit j) split.symm
  rw [splitBit]
  change (2^i*(2*(q/2)+(1-q%2))+r).testBit j = _
  rw [Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul_add _ small]
  by_cases low : j < i
  · simp [low, ne_of_lt low]
  · simp only [low, ↓reduceIte]
    by_cases here : j = i
    · subst j
      simp only [Nat.sub_self, ↓reduceIte, Nat.testBit_zero, Nat.mul_add_mod, Nat.mod_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
    · have gt : 0 < j-i := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt gt)
      rw [if_neg here, hk, Nat.testBit_succ, Nat.testBit_succ,
        Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by omega : 1-q%2 < 2), add_zero]

private structure PackedSeed where
  bits : ℕ
  pos : Point
  dir : Dir
  deriving DecidableEq

private def PackedSeed.state (p : PackedSeed) : State :=
  ⟨fun q => if inReplayBox q then readBit p.bits (cellIndex q) else false, p.pos, p.dir⟩

private def PackedSeed.next (p : PackedSeed) : PackedSeed :=
  let h := turn (readBit p.bits (cellIndex p.pos)) p.dir
  ⟨flipBit p.bits (cellIndex p.pos), p.pos + vec h, h⟩

private theorem PackedSeed.next_state (p : PackedSeed) (inside : inReplayBox p.pos) :
    p.next.state = step p.state := by
  simp only [PackedSeed.next, PackedSeed.state, step, if_pos inside]
  congr 1
  funext q
  by_cases box : inReplayBox q
  · have same : cellIndex q = cellIndex p.pos ↔ q = p.pos :=
      ⟨cellIndex_inj box inside, fun eq => congrArg cellIndex eq⟩
    simp only [box, if_true, readBit_flipBit, same]
  · have ne : q ≠ p.pos := fun eq => box (eq ▸ inside)
    simp [box, ne]

private def blankPacked : PackedSeed := ⟨0, (0,0), .north⟩

private def blankNorth : State := ⟨fun _ => false, (0,0), .north⟩

private theorem blankPacked_state : blankPacked.state = blankNorth := by
  simp only [blankPacked, PackedSeed.state, blankNorth]
  congr 1
  funext p
  simp [readBit]

private def blankReads : ℕ := 0xb4c33cd0bc2178487a16186c35b4c33cd0bc2178487a16186c35b4c33cd0bc2178487a1618

private def blankReplaySpec (t : ℕ) (pos : Point) (dir : Dir) (color : Bool) : Bool :=
  decide (((pos.1-pos.2-7).natAbs ≤ 41 ∧ (t = 9922 → pos.1-pos.2 = -34) ∧
    (t = 8918 → pos.1-pos.2 = 48)) ∧
    (t < 10095 → -19 ≤ pos.1) ∧ (t < 10199 → -21 ≤ pos.1) ∧
    (t = 10095 → pos = (-20,7) ∧ dir = .west) ∧
    (t = 10199 → pos = (-22,5) ∧ dir = .west) ∧
    (10287 ≤ t ∧ t < 10391 → pos.1 ≤ -20) ∧
    (10095 ≤ t → color = readBit blankReads (t-10095)))

private def checkBlankReplay : ℕ → ℕ → PackedSeed → Option PackedSeed
  | 0, _, p => some p
  | n+1, t, p =>
    if inReplayBox p.pos ∧ blankReplaySpec t p.pos p.dir (readBit p.bits (cellIndex p.pos)) = true
    then checkBlankReplay n (t+1) p.next
    else none

private theorem checkBlankReplay_sound (n t : ℕ) (p q : PackedSeed)
    (verified : checkBlankReplay n t p = some q) : q.state = run p.state n ∧
      ∀ i < n, blankReplaySpec (t+i) (run p.state i).pos (run p.state i).dir (read p.state i) = true := by
  induction n generalizing t p with
  | zero =>
    have same : p = q := Option.some.inj verified
    exact ⟨congrArg PackedSeed.state same.symm, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    by_cases good : inReplayBox p.pos ∧
        blankReplaySpec t p.pos p.dir (readBit p.bits (cellIndex p.pos)) = true
    · simp only [checkBlankReplay, if_pos good] at verified
      obtain ⟨last, history⟩ := ih (t+1) p.next verified
      have suffix (i : ℕ) : run p.next.state i = run p.state (i+1) := by
        rw [p.next_state good.1, show step p.state = run p.state 1 by rfl, ← run_add, Nat.add_comm]
      refine ⟨last.trans (suffix n), ?_⟩
      intro i hi
      cases i with
      | zero => simpa only [Nat.add_zero, run, read, PackedSeed.state, if_pos good.1] using good.2
      | succ i =>
        have h := history i (by omega)
        simp only [read, suffix, show t+1+i = t+(i+1) by omega] at h
        exact h
    · simp [checkBlankReplay, good] at verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem blankReplay_checked : (checkBlankReplay 10391 0 blankPacked).isSome = true := by
  decide +kernel

private theorem blankReplay_verified (t : ℕ) (h : t < 10391) :
    blankReplaySpec t (run blankNorth t).pos (run blankNorth t).dir (read blankNorth t) = true := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp blankReplay_checked
  have verified := (checkBlankReplay_sound 10391 0 blankPacked q hq).2 t h
  simpa only [Nat.zero_add, blankPacked_state] using verified

set_option maxRecDepth 4096 in
private theorem blankReads_repeat : ∀ i : Fin 192,
    readBit blankReads i.val = readBit blankReads (104+i.val) := by
  decide +kernel

private theorem blankNorth_translates : TranslatesFrom (run blankNorth 10095) 104 (-2,-2) := by
  let c := blankNorth
  have facts (t : ℕ) (h : t < 10391) := of_decide_eq_true (blankReplay_verified t h)
  have start := (facts 10095 (by decide)).2.2.2.1 rfl
  have finish := (facts 10199 (by decide)).2.2.2.2.1 rfl
  have shifted : run (run c 10095) 104 = run c 10199 := by rw [← run_add]
  have drift : relPos (run c 10095) 104 = (-2,-2) := by
    change (run (run c 10095) 104).pos - (run c 10095).pos = _
    rw [shifted, start.1, finish.1]
    decide
  have admissible : Admissible .west c 0 := ⟨by decide, fun _ black => by cases black⟩
  have rec₀ : front .west c 0 10094 < project .west (run c 10095).pos := by
    rw [start.1]
    apply front_lt_of_history _ _ _ _ _ (by decide)
    intro i hi
    have x := (facts i (by omega)).2.1 (by omega)
    change -19 ≤ (run c i).pos.1 at x
    change -(run c i).pos.1 < 20
    omega
  have rec₁ : front .west c 0 10198 < project .west (run c 10199).pos := by
    rw [finish.1]
    apply front_lt_of_history _ _ _ _ _ (by decide)
    intro i hi
    have x := (facts i (by omega)).2.2.1 (by omega)
    change -21 ≤ (run c i).pos.1 at x
    change -(run c i).pos.1 < 22
    omega
  have heading : (run c 10095).dir = (run (run c 10095) 104).dir := by
    rw [shifted, start.2, finish.2]
  have reads (i : ℕ) (hi : i < 192) : read (run c 10095) i = read (run (run c 10095) 104) i := by
    have readAt (t j : ℕ) : read (run c t) j = read c (t+j) := by simp only [read, run_add]
    have good (t : ℕ) (lo : 10095 ≤ t) (hi : t < 10391) :
        read c t = readBit blankReads (t-10095) := (facts t hi).2.2.2.2.2.2 lo
    rw [shifted, readAt, readAt, good _ (by omega) (by omega), good _ (by omega) (by omega),
      show 10095+i-10095 = i by omega, show 10199+i-10095 = 104+i by omega]
    exact blankReads_repeat ⟨i, hi⟩
  have band (j : ℕ) (lo : 192 ≤ j) (hi : j < 192+104) :
      0 ≤ project .west (relPos (run c 10095) j) := by
    have forward := (facts (10095+j) (by omega)).2.2.2.2.2.1 ⟨by omega, by omega⟩
    change (run c (10095+j)).pos.1 ≤ -20 at forward
    rw [relPos, ← run_add, start.1]
    change 0 ≤ -((run c (10095+j)).pos.1-(-20))
    omega
  have first := virgin_at_strict_record admissible 10094 rec₀
  have second := virgin_at_strict_record admissible 10198 rec₁
  rw [← shifted] at second
  have tail := fresh_pump (project .west) (run c 10095) 104 192 (by decide)
    (by rw [drift]; decide) first second (prefix_of_word _ _ 192 heading reads) band
  rwa [drift] at tail

private theorem blankNorth_inside (t : ℕ) : ((run blankNorth t).pos.1-(run blankNorth t).pos.2-7).natAbs ≤ 41 := by
  apply projection_bound_of_translating_period (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ)
    blankNorth blankNorth_translates (by decide) 7 41
  intro i hi
  exact (of_decide_eq_true (blankReplay_verified i (by omega))).1.1

private def headPaint (ink : Bool) (h : Dir) : State :=
  ⟨fun p => if p = 0 then ink else false, 0, h⟩

private theorem headPaint_north_fits (ink : Bool) : FitsDiagonalStrip (headPaint ink .north) 41 := by
  cases ink with
  | false =>
    have eq : headPaint false .north = blankNorth := by simp [headPaint, blankNorth]
    rw [eq]
    exact Or.inr ⟨7, blankNorth_inside⟩
  | true =>
    let c := headPaint true .north
    have white : step c = ⟨fun _ => false, (-1,0), .west⟩ := by
      unfold c headPaint step
      simp only [↓reduceIte, turn, left, vec, zero_add]
      congr 1
      funext p
      by_cases h : p = 0 <;> simp [h]
    have normalized : rebase (step c) (-1,0) = rotateQuarter blankNorth := by
      rw [white]
      rfl
    have position (t : ℕ) : (run c (t+1)).pos = quarterTurn (run blankNorth t).pos + (-1,0) := by
      have trace := run_rebase_pos (step c) (-1,0) t
      rw [normalized, run_rotateQuarter] at trace
      change quarterTurn (run blankNorth t).pos = (run (step c) t).pos - (-1,0) at trace
      have eq := eq_add_of_sub_eq trace.symm
      simpa only [← show run c 1 = step c by rfl, ← run_add, Nat.add_comm 1 t] using eq
    apply Or.inl
    refine ⟨6, fun t => ?_⟩
    cases t with
    | zero => decide
    | succ t =>
      change (diagonal (run c (t+1)).pos - 6).natAbs ≤ 41
      rw [position]
      have shift (p : Point) : diagonal (quarterTurn p + (-1,0)) - 6 = p.1-p.2-7 := by
        change (-p.2 + (-1) + (p.1 + 0) - 6) = _
        omega
      rw [shift]
      exact blankNorth_inside t

private theorem rotate_preserves_fit {c : State} {w : ℕ} (fits : FitsDiagonalStrip c w) :
    FitsDiagonalStrip (rotateQuarter c) w := by
  rcases fits with ⟨s, bound⟩ | ⟨s, bound⟩
  · refine Or.inr ⟨-s, fun t => ?_⟩
    rw [run_rotateQuarter]
    let p := (run c t).pos
    change (-p.2-p.1-(-s)).natAbs ≤ w
    rw [show -p.2-p.1-(-s) = -(diagonal p-s) by unfold diagonal; omega, Int.natAbs_neg]
    exact bound t
  · refine Or.inl ⟨s, fun t => ?_⟩
    rw [run_rotateQuarter]
    let p := (run c t).pos
    change (-p.2+p.1-s).natAbs ≤ w
    rw [show -p.2+p.1-s = p.1-p.2-s by omega]
    exact bound t

private theorem headPaint_fits (ink : Bool) (h : Dir) : FitsDiagonalStrip (headPaint ink h) 41 := by
  have turn (d : Dir) : FitsDiagonalStrip (headPaint ink d) 41 →
      FitsDiagonalStrip (headPaint ink (left d)) 41 := by
    have same : rotateQuarter (headPaint ink d) = headPaint ink (left d) := by
      simp only [rotateQuarter, headPaint, map_zero]
      congr 1
      funext p
      simp only [map_eq_zero_iff _ (AddEquiv.injective _)]
    intro fits
    rw [← same]
    exact rotate_preserves_fit fits
  have north := headPaint_north_fits ink
  have west := turn .north north
  have south := turn .west west
  have east := turn .south south
  cases h <;> assumption

/-- Every seed of diameter zero fits in a strip of half-width 41. -/
theorem fitsDiagonalStrip_of_zero_diameter (c : State) (diam : SeedDiameterLE c 0) :
    FitsDiagonalStrip c 41 := by
  have atHead (p : Point) (black : c.board p = true) : p = c.pos := by
    have bound := diam p (Set.mem_insert_of_mem _ black) c.pos (Set.mem_insert _ _)
    change max (p.1-c.pos.1).natAbs (p.2-c.pos.2).natAbs ≤ 0 at bound
    apply Prod.ext
    · exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp ((le_max_left _ _).trans bound)))
    · exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp ((le_max_right _ _).trans bound)))
  have normalized : rebase c c.pos = headPaint (c.board c.pos) c.dir := by
    simp only [rebase, headPaint, sub_self]
    congr 1
    funext p
    by_cases h : p = 0
    · simp [h]
    · have black : c.board (c.pos+p) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro yes
        apply h
        exact add_left_cancel (show c.pos+p = c.pos+0 by simpa only [add_zero] using atHead _ yes)
      simp [h, black]
  apply (fitsDiagonalStrip_rebase_iff c c.pos 41).mp
  rw [normalized]
  exact headPaint_fits _ _

theorem diameterWidthBound_zero_le : diameterWidthBound 0 ≤ 41 :=
  diameterWidthBound_is_least 0 41 (fun c _ diam _ => fitsDiagonalStrip_of_zero_diameter c diam)

private theorem blankNorth_width_lower (w : ℕ) (fits : FitsDiagonalStrip blankNorth w) : 41 ≤ w := by
  rcases fits with ⟨s, bound⟩ | ⟨s, bound⟩
  · have noDrift := projection_zero_of_bounded_prefix diagonalHom blankNorth blankNorth_translates s w
      (fun t _ => bound t)
    change (-4 : ℤ) = 0 at noDrift
    omega
  · have low := (of_decide_eq_true (blankReplay_verified 9922 (by decide))).1.2.1 rfl
    have high := (of_decide_eq_true (blankReplay_verified 8918 (by decide))).1.2.2 rfl
    have lo := (natAbs_le_iff_bounds _ _).mp (bound 9922)
    have hi := (natAbs_le_iff_bounds _ _).mp (bound 8918)
    rw [low] at lo
    rw [high] at hi
    omega

/-- The blank seed attains the diameter-zero bound. -/
theorem diameterWidthBound_zero : diameterWidthBound 0 = 41 := by
  apply le_antisymm diameterWidthBound_zero_le
  have finite : FiniteInk blankNorth := by
    apply (∅ : Finset Point).finite_toSet.subset
    intro p black
    cases black
  have diam : SeedDiameterLE blankNorth 0 := by
    have sites : seedSites blankNorth = ({(0,0)} : Set Point) := by
      ext p
      simp [seedSites, blankNorth]
    intro p hp q hq
    simp only [sites, Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    decide
  exact blankNorth_width_lower _ (fits_at_diameterWidthBound_of_confined blankNorth finite 0 diam
    ⟨41, Or.inr ⟨7, blankNorth_inside⟩⟩)

/-- The blank orbit and the delayed-turn family give complementary obstructions. -/
theorem diameterWidthBound_lower_all (D : ℕ) :
    max 41 (D+3) ≤ diameterWidthBound D := by
  have blank : 41 ≤ diameterWidthBound D := by
    rw [← diameterWidthBound_zero]
    exact diameterWidthBound_mono (Nat.zero_le D)
  refine max_le blank ?_
  by_cases hD : 9 ≤ D
  · exact diameterWidthBound_lower D hD
  · omega

end Langton
