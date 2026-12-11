import Langton.StripSavings

/-! A finite standard-highway seed whose drift crosses every x+y strip.
The frame is rooted at a fresh record of the standard period-104 orbit.
The proof checks a finite replay and then uses `fresh_pump` for the tail. -/

namespace Langton

private structure Frame where
  paint : List Point
  pos : Point
  dir : Dir
  deriving DecidableEq

private def Frame.state (f : Frame) : State :=
  ⟨f.paint.contains, f.pos, f.dir⟩

private def Frame.next (f : Frame) : Frame :=
  let b := f.paint.contains f.pos
  let d := turn b f.dir
  ⟨if b then f.paint.filter (fun p => p != f.pos) else f.pos :: f.paint, f.pos + vec d, d⟩

private theorem Frame.next_state (f : Frame) : f.next.state = step f.state := by
  unfold Frame.next Frame.state step
  dsimp only
  congr 1
  funext p
  by_cases hp : p = f.pos
  · subst p
    cases h : f.paint.contains f.pos
    · simp [h, List.contains_iff_mem]
    · simp [h, List.contains_iff_mem, List.mem_filter]
  · apply Bool.eq_iff_iff.mpr
    cases h : f.paint.contains f.pos <;>
      simp [h, hp, List.contains_iff_mem, List.mem_filter]

private def seedFrame : Frame :=
  ⟨[(-3,-3),(-3,-2),(-2,-4),(-2,-2),(-2,-1),(-2,0),(-2,1),(-1,-4),
     (-1,-2),(-1,-1),(-1,0),(0,-3),(1,-3),(1,-2),(2,-3)], (0,0), .north⟩

def crossingHighwaySeed : State := seedFrame.state

theorem crossingHighwaySeed_finite : FiniteInk crossingHighwaySeed := by
  apply seedFrame.paint.toFinset.finite_toSet.subset
  intro p hp
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hp)

theorem crossingHighwaySeed_ink_bounds {p : Point} (black : crossingHighwaySeed.board p = true) :
    -3 ≤ p.1 ∧ p.1 ≤ 2 ∧ -4 ≤ p.2 ∧ p.2 ≤ 1 := by
  have check : seedFrame.paint.all (fun q =>
      decide (-3 ≤ q.1 ∧ q.1 ≤ 2 ∧ -4 ≤ q.2 ∧ q.2 ≤ 1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check p (List.contains_iff_mem.mp black))

private def Frame.replay (f : Frame) : ℕ → Frame
  | 0 => f
  | t+1 => (Frame.replay f t).next

private theorem Frame.replay_state (f : Frame) (t : ℕ) : (f.replay t).state = run f.state t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Frame.replay, Frame.next_state, ih, run]

private def replay (t : ℕ) := seedFrame.replay t

private theorem replay_state (t : ℕ) : (replay t).state = run crossingHighwaySeed t :=
  seedFrame.replay_state t

private def whiteAhead (π : Point →+ ℤ) (f : Frame) : Bool :=
  f.paint.all fun z => decide (π z < π f.pos)

private theorem whiteAhead_virgin (π : Point →+ ℤ) (f : Frame) (h : whiteAhead π f = true) :
    Virgin π f.state := by
  intro z hz
  by_cases b : f.paint.contains (f.pos+z) = true
  · have hmem := List.contains_iff_mem.mp b
    have hless : π (f.pos+z) < π f.pos :=
      of_decide_eq_true (List.all_eq_true.mp h _ hmem)
    rw [map_add] at hless
    omega
  · exact Bool.eq_false_of_not_eq_true b

private theorem initialWhite : whiteAhead diagonalHom seedFrame = true := by decide
private theorem nextWhite : whiteAhead diagonalHom (replay 104) = true := by decide +kernel
private theorem endpoint : (replay 104).pos = (2,2) ∧ (replay 104).dir = .north := by decide +kernel

set_option maxRecDepth 8192 in
private theorem prefixReads : ∀ j : Fin 162,
    (replay j.val).paint.contains (replay j.val).pos =
      (replay (104+j.val)).paint.contains (replay (104+j.val)).pos := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem forwardBand :
    ∀ j : Fin 104, 0 ≤ diagonal (replay (162+j.val)).pos := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem crossingHighwaySeed_translates : TranslatesFrom crossingHighwaySeed 104 (2,2) := by
  have displacement : relPos crossingHighwaySeed 104 = (2,2) := by
    unfold relPos
    rw [← replay_state 104]
    change (replay 104).pos - (0 : Point) = _
    rw [sub_zero, endpoint.1]
  have startVirgin : Virgin diagonalHom crossingHighwaySeed :=
    whiteAhead_virgin diagonalHom seedFrame initialWhite
  have endVirgin : Virgin diagonalHom (run crossingHighwaySeed 104) := by
    rw [← replay_state 104]
    exact whiteAhead_virgin _ _ nextWhite
  have matching : Prefix crossingHighwaySeed (run crossingHighwaySeed 104) 162 := by
    apply prefix_of_word
    · rw [← replay_state 104]
      change Dir.north = (replay 104).dir
      exact endpoint.2.symm
    · intro i hi
      unfold read
      rw [← run_add, ← replay_state i, ← replay_state (104+i)]
      exact prefixReads ⟨i, hi⟩
  have band : ∀ i, 162 ≤ i → i < 162+104 → 0 ≤ diagonalHom (relPos crossingHighwaySeed i) := by
    intro i hi hlast
    have h := forwardBand ⟨i-162, by omega⟩
    change 0 ≤ diagonal (replay (162+(i-162))).pos at h
    rw [show 162+(i-162) = i by omega] at h
    unfold relPos
    rw [← replay_state i]
    change 0 ≤ diagonal ((replay i).pos - (0 : Point))
    simpa only [sub_zero] using h
  have drift : 0 < diagonalHom (relPos crossingHighwaySeed 104) := by
    rw [displacement]
    decide
  simpa only [displacement] using
    fresh_pump diagonalHom crossingHighwaySeed 104 162 (by decide) drift
      startVirgin endVirgin matching band

theorem crossingHighwaySeed_no_diagonalStripSaving : ¬ DiagonalStripSaving crossingHighwaySeed :=
  no_diagonalStripSaving_of_crossing (T := 0) crossingHighwaySeed_translates (by decide)

theorem not_all_finite_seeds_have_fixed_orientation_strip_saving :
    ¬ ∀ c : State, FiniteInk c → DiagonalStripSaving c := by
  intro h
  exact crossingHighwaySeed_no_diagonalStripSaving
    (h crossingHighwaySeed crossingHighwaySeed_finite)

theorem not_all_finite_seeds_have_antidiagonal_strip_saving :
    ¬ ∀ c : State, FiniteInk c → DiagonalStripSaving (rotateQuarter c) := by
  intro h
  have once := (translates_rotateQuarter_iff _ _ _).mpr crossingHighwaySeed_translates
  have twice := (translates_rotateQuarter_iff _ _ _).mpr once
  exact no_diagonalStripSaving_of_crossing (T := 0) twice (by decide)
    (h (rotateQuarter crossingHighwaySeed) (finiteInk_rotateQuarter crossingHighwaySeed_finite))

theorem crossingHighwaySeed_has_eitherDiagonalStripSaving :
    EitherDiagonalStripSaving crossingHighwaySeed :=
  (eitherDiagonalStripSaving_iff_diagonal_translation _ crossingHighwaySeed_finite).mpr
    ⟨0, 104, (2,2), crossingHighwaySeed_translates, Or.inr (by decide)⟩

private theorem run_step_add_one (c : State) (n : ℕ) : run (step c) n = run c (n+1) := by
  have h := (run_add c 1 n).symm
  change run (step c) n = run c (1+n) at h
  simpa only [Nat.add_comm] using h

private def Frame.bits (f : Frame) : ℕ → List Bool
  | 0 => []
  | n+1 => f.paint.contains f.pos :: Frame.bits f.next n

private theorem Frame.bits_spec (f : Frame) (m i : ℕ) (hi : i < m) :
    (f.bits m)[i]? = some (read f.state i) := by
  induction m generalizing f i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h := ih f.next i (by omega)
      change (f.next.bits m)[i]? = _
      rwa [Frame.next_state, read, run_step_add_one] at h

private def Frame.allPositions (pred : Point → Bool) (f : Frame) : ℕ → Bool
  | 0 => true
  | n+1 => pred f.pos && Frame.allPositions pred f.next n

private theorem Frame.allPositions_spec {pred : Point → Bool} (f : Frame) (n i : ℕ)
    (ok : f.allPositions pred n = true) (hi : i < n) : pred (run f.state i).pos = true := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have check := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact check.1
    | succ i =>
      have h := ih f.next i check.2 (by omega)
      rwa [Frame.next_state, run_step_add_one] at h

private def transverseHom : Point →+ ℤ := AddMonoidHom.snd ℤ ℤ - AddMonoidHom.fst ℤ ℤ

private def redirectedFrame : Frame := { seedFrame with paint := (6,4) :: seedFrame.paint }

private def unpackPaint (word : ℕ) : ℕ → List Point
  | 0 => []
  | n+1 => (((word % 128 : ℕ) : ℤ)-64, (((word / 128) % 128 : ℕ) : ℤ)-64) ::
    unpackPaint (word / 16384) n

private def packedFrame (pos : Point) (dir : Dir) (count word : ℕ) : Frame :=
  ⟨unpackPaint word count, pos, dir⟩

private def checkChain (inFront : Point → Bool) (f : Frame) : List (ℕ × Frame) → Bool
  | [] => true
  | (n, g)::cs =>
    (decide (f.replay n = g) && f.allPositions inFront n) && checkChain inFront g cs

private def chainTime : List (ℕ × Frame) → ℕ
  | [] => 0
  | (n, _)::cs => n + chainTime cs

private def chainEnd (f : Frame) : List (ℕ × Frame) → Frame
  | [] => f
  | (_,g)::cs => chainEnd g cs

private theorem checkChain_spec (inFront : Point → Bool) (f : Frame) (xs : List (ℕ × Frame))
    (check : checkChain inFront f xs = true) :
    run f.state (chainTime xs) = (chainEnd f xs).state ∧
      ∀ i < chainTime xs, inFront (run f.state i).pos = true := by
  induction xs generalizing f with
  | nil => exact ⟨rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons a rest ih =>
    obtain ⟨n,g⟩ := a
    have tests := Bool.and_eq_true_iff.mp check
    have block := Bool.and_eq_true_iff.mp tests.1
    have atEnd : run f.state n = g.state :=
      (f.replay_state n).symm.trans (congrArg Frame.state (of_decide_eq_true block.1))
    have remaining := ih g tests.2
    constructor
    · rw [chainTime, run_add, atEnd, remaining.1, chainEnd]
    · intro i hi
      by_cases hfirst : i < n
      · exact f.allPositions_spec n i block.2 hfirst
      · have hsum : i = n+(i-n) := by omega
        rw [hsum, run_add, atEnd]
        apply remaining.2
        change i < n + chainTime rest at hi
        omega

-- These snapshots bound kernel replay to short blocks. The checker verifies
-- every transition and the position predicate within each block.
private def firstTurnCut : Frame :=
  packedFrame (4,4) .north 40 0x891a1bf84fa13f82fdf3e7af9ebf7b0dec07d09f447d0e243870a2c18b0a2428902241870614183060407f01fc18509fc57f0a042810e044831a046811614583160c4850e1c3

private def turnCheckpoints : List (ℕ × Frame) :=
  [
    (64, packedFrame (6,6) .north 52 0x86fe13e84fe0bf7cf9ebe7afdec37b01f427d11f43870a2c18b0a2428902241870614183060407f01fc18509fc57f0a042810e044831a046811614583160c4850e1c589121c7871a2488d262c98f22446911e3c58d1a24689162c5),
    (64, packedFrame (4,6) .north 44 0x86fe13e84fe0bf7cf9ebe7afdec37b01f427d11f438b0624089061c18101fc07f05fc57f0a044831a04681160c5871e1c689223498b263c8911a447891a44491163c38d0a142830a0c38512244),
    (64, packedFrame (6,0) .north 56 0x86fe13e84fe0bf7cf9ebe7afdec37b01f427d11f4389020407f01fc17f0a0c6811a1c7871a2488d262c98f22446911e2469112445830a14489123458b162c4910e4c1930a4408f0633f8efe3c08d062c2890a1c2850e043830e0c48115f467d15fc5),
    (64, packedFrame (6,2) .south 66 0x86fe13e84fe0bf7cf9ebe7afdec37b01f427d11f4389020407f01fc17f0a2488d262c98f22446911e2469112445830a14489123458b162c4910e4c1930a4408f0633f8efe3c08d062c2890a1c2850e043830e0c47d15ec77b19f488125fc981160c5831a0c785260c9832214587161c88522147),
    (64, packedFrame (2,10) .north 72 0x86fe13e84fe0bf7cf9ebe7afdec37b01f427d11f4389020407f01fc17f0a2488d262c98f22246830a1448b164c191023c18cfe3bf8f023418b0a242870a143810e0c38311f457b1dec67d220497f26045831e14983260c88722148851e14587122438b0e3448f1a3468d163c29322448911e44695164c4970e5c495124c2),
    (64, packedFrame (0,6) .north 84 0x86fe13e84fe0bf7cf9ebe7afdec37b01f427d11f4389020407f01fc17f0a2488d262c98f22246830a1448b1633f8b0a242870a143810e0c38311f457b1dec67d220497f26045831e14983260c88722148851e14587122438b0e3448f1a3468d164c89122447911a54593125c39712544950a543930e54196fe5c094fa4bf90f64bd92fa3be90fa43f91024418f0a3428b062c0),
    (64, packedFrame (2,0) .north 88 0x84f9f3e7af9ebf7b0dec07d09f447d0dfc089223498b263c8891a1448b16242870a1438311f457b1dec67d220497f26045831e14983260c88722148851e14587122438b0e3448f1a3468d164c89122447911a54593125c39712544950a543930e54196fe5c094fa4bf90f64bd92fa3be90fa43f91024418f0a1c18cfa3418b062c08afe23d8af62be86fa23e88fe1c085020c081060437f0dfc2),
    (64, packedFrame (6,8) .north 88 0x84f9f3e7af9ebf7b0dec07d09f447d0dfc089223498b263c88709f457b1dec67d220497f26045831e14983260c88722148851e3469322448911e44695164c4970e5c49512542950e4c395065bf970253e92fe43d92f64be8efa43e90fe44091061c18cfa2c08afe23d8af62be86fa23e88fe1c085020c08105fc37f0a0428112043830e14687162458f123438d0a24489062c18b0a2c38d123c5),
    (64, packedFrame (4,8) .south 102 0x84f9f3e7af9ebf7b0dec07d09f447d0dfc089223498b261c27d15ec77b19f488125fc981160c785260c983221c88522147970e5c49512542950e4c395065bf970253e92fe43d92f64be8efa43e90fe44091061c18cfa2c08afe23d8af62be86fa23e88fe1c085020c08105fc37f0a0428112043830e14687162458f123438d0a24489062c18b0a2c38d124468f1a2c78b1a3468d223478f1e4498f263c8911e54993265c8951e646991e5c797165c6951a4c5),
    (47, packedFrame (-2,11) .west 111 0x213e7cf9ebe7afdec37b01f427d11f437f022488d262c98709f457b1dec67d220497f26045831e14983260c88722148851e5c4951253e92fe43d92f64be8efa43e90fe44091061c18cfa2c08afe23d8af62be86fa23e88fe1c085020c08105fc37f0a0428112043830e14687162458f123438d0a24489062c18b0a2c38d124468f1a2c78b1a3468d223478f1e4498f263c8911e54993265c8951e646991e5c797165c6951a4c591124439302643930e4c2950a5c29b066c2990a64099065c1950253f)
  ]

private def inFront (p : Point) : Bool := decide (0 ≤ diagonal p ∧ diagonal p ≤ 19)

set_option maxRecDepth 8192 in
private theorem firstTurnCut_check : redirectedFrame.replay 208 = firstTurnCut := by decide +kernel

set_option maxRecDepth 8192 in
private theorem turnCheckpoints_check : checkChain inFront firstTurnCut turnCheckpoints = true := by
  decide +kernel

private theorem firstTurnCut_state : firstTurnCut.state = run redirectedFrame.state 208 := by
  rw [← firstTurnCut_check, Frame.replay_state]

private def redirectedStart := chainEnd firstTurnCut turnCheckpoints
private def redirectedEnd := redirectedStart.replay 104

private theorem redirectedStart_state : redirectedStart.state = run redirectedFrame.state 831 := by
  have h := (checkChain_spec inFront firstTurnCut turnCheckpoints turnCheckpoints_check).1
  change run firstTurnCut.state 623 = redirectedStart.state at h
  rw [firstTurnCut_state, ← run_add] at h
  exact h.symm

set_option maxRecDepth 8192 in
private theorem redirected_checks :
    whiteAhead transverseHom redirectedStart = true ∧
    whiteAhead transverseHom redirectedEnd = true ∧
    redirectedEnd.pos - redirectedStart.pos = (-2,2) ∧
    redirectedStart.dir = redirectedEnd.dir ∧
    redirectedStart.bits 162 = redirectedEnd.bits 162 ∧
    (redirectedStart.replay 162).allPositions
      (fun p => decide (0 ≤ transverseHom (p-redirectedStart.pos))) 104 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem redirected_translates :
    TranslatesFrom (run redirectedFrame.state 831) 104 (-2,2) := by
  rw [← redirectedStart_state]
  obtain ⟨white₀, white₁, displacement, heading, wordsMatch, band⟩ := redirected_checks
  have hend : redirectedEnd.state = run redirectedStart.state 104 :=
    redirectedStart.replay_state 104
  have hD : relPos redirectedStart.state 104 = (-2,2) := by
    rw [relPos, ← hend]
    exact displacement
  have front₀ := whiteAhead_virgin transverseHom redirectedStart white₀
  have front₁ : Virgin transverseHom (run redirectedStart.state 104) := by
    rw [← hend]
    exact whiteAhead_virgin transverseHom redirectedEnd white₁
  have matching : Prefix redirectedStart.state (run redirectedStart.state 104) 162 := by
    rw [← hend]
    apply prefix_of_word
    · change redirectedStart.dir = redirectedEnd.dir
      exact heading
    · intro i hi
      have h₀ := redirectedStart.bits_spec 162 i hi
      have h₁ := redirectedEnd.bits_spec 162 i hi
      rw [wordsMatch, h₁] at h₀
      exact (Option.some.inj h₀).symm
  have ahead (i : ℕ) (lo : 162 ≤ i) (hi : i < 162+104) :
      0 ≤ transverseHom (relPos redirectedStart.state i) := by
    have h := Frame.allPositions_spec (redirectedStart.replay 162) 104 (i-162) band (by omega)
    rw [Frame.replay_state, ← run_add, show 162+(i-162) = i by omega] at h
    exact of_decide_eq_true h
  have positive : 0 < transverseHom (relPos redirectedStart.state 104) := by rw [hD]; decide
  simpa only [hD] using
    fresh_pump transverseHom redirectedStart.state 104 162 (by decide) positive
      front₀ front₁ matching ahead

set_option maxRecDepth 8192 in
private theorem redirected_period_in_front : redirectedStart.allPositions inFront 104 = true := by
  decide +kernel

private theorem redirected_after_boundary_in_front (n : ℕ) :
    0 ≤ diagonal (run redirectedFrame.state (208+n)).pos ∧
      diagonal (run redirectedFrame.state (208+n)).pos ≤ 19 := by
  have short (j : ℕ) (hj : j < 727) :
      0 ≤ diagonal (run redirectedFrame.state (208+j)).pos ∧
      diagonal (run redirectedFrame.state (208+j)).pos ≤ 19 := by
    by_cases before : j < 623
    · have h := (checkChain_spec inFront firstTurnCut turnCheckpoints turnCheckpoints_check).2
        j (show j < chainTime turnCheckpoints from before)
      rw [firstTurnCut_state, ← run_add] at h
      exact of_decide_eq_true h
    · have h := redirectedStart.allPositions_spec 104 (j-623) redirected_period_in_front (by omega)
      rw [redirectedStart_state, ← run_add, show 831+(j-623) = 208+j by omega] at h
      exact of_decide_eq_true h
  by_cases h : n < 727
  · exact short n h
  · let k := 208+n-831
    have hrew : 208+n = 831+(104*(k/104)+k%104) := by
      rw [Nat.div_add_mod]
      dsimp only [k]
      omega
    rw [hrew, run_add, translates_pos_offset redirected_translates, diagonal_add_nsmul]
    have hD : diagonal ((-2,2) : Point) = 0 := by decide
    rw [hD, mul_zero, add_zero, ← run_add]
    have hrem : k%104 < 104 := Nat.mod_lt _ (by decide)
    have hphase : 831+k%104 = 208+(623+k%104) := by omega
    rw [hphase]
    exact short _ (by omega)

def plantBlack (p : Point) (c : State) : State :=
  ⟨fun q => if q = p then true else c.board q, c.pos, c.dir⟩

private theorem step_plantBlack (c : State) (p : Point) (hn : c.pos ≠ p) :
    step (plantBlack p c) = plantBlack p (step c) := by
  simp only [step, plantBlack, if_neg hn]
  congr 1
  funext q
  by_cases hp : q = p
  · have hq : q ≠ c.pos := fun eq => hn (eq.symm.trans hp)
    simp [hp, hn.symm, hq]
  · simp [hp]

theorem run_plantBlack (c : State) (p : Point) (n : ℕ)
    (unread : ∀ i < n, (run c i).pos ≠ p) :
    run (plantBlack p c) n = plantBlack p (run c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih (fun i hi => unread i (by omega)), step_plantBlack _ _ (unread n (by omega)), ← run]

def periodOffset (j : ℕ) : Point := j • ((2,2) : Point)
def delayedBlackCell (j : ℕ) : Point := periodOffset j + (2,0)

/-- Add a single black cell just ahead of the j-th period boundary. -/
def delayedTurnSeed (j : ℕ) : State := plantBlack (delayedBlackCell j) crossingHighwaySeed

private theorem redirected_eq : redirectedFrame.state = delayedTurnSeed 2 := by
  change State.mk (fun q => ((6,4)::seedFrame.paint).contains q) seedFrame.pos seedFrame.dir =
    State.mk (fun q => if q = ((6,4) : Point) then true else seedFrame.paint.contains q)
      seedFrame.pos seedFrame.dir
  congr 1
  funext q
  apply Bool.eq_iff_iff.mpr
  by_cases h : q = ((6,4) : Point) <;> simp [h, List.contains_iff_mem]

theorem delayedTurn_reference_translates :
    TranslatesFrom (run (delayedTurnSeed 2) 831) 104 (-2,2) := by
  exact redirected_eq ▸ redirected_translates

theorem delayedTurn_reference_in_front (n : ℕ) :
    0 ≤ diagonal (run (delayedTurnSeed 2) (208+n)).pos := by
  exact redirected_eq ▸ (redirected_after_boundary_in_front n).1

theorem delayedTurn_reference_upper (n : ℕ) :
    diagonal (run (delayedTurnSeed 2) (208+n)).pos ≤ 19 := by
  exact redirected_eq ▸ (redirected_after_boundary_in_front n).2

private theorem checkChain_take (f : Frame) (xs : List (ℕ × Frame))
    (h : checkChain inFront f xs = true) (n : ℕ) :
    checkChain inFront f (xs.take n) = true := by
  induction xs generalizing f n with
  | nil => simp [checkChain]
  | cons pair xs ih =>
    obtain ⟨m,g⟩ := pair
    cases n with
    | zero => rfl
    | succ n =>
      have good := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨good.1, ih g good.2 n⟩

set_option maxRecDepth 8192 in
/-- The reference turn touches its largest diagonal level on move 753. -/
theorem delayedTurn_reference_peak :
    diagonal (run (delayedTurnSeed 2) (208+545)).pos = 19 := by
  let cut := chainEnd firstTurnCut (turnCheckpoints.take 8)
  have checkpoint : run firstTurnCut.state 512 = cut.state :=
    (checkChain_spec inFront firstTurnCut (turnCheckpoints.take 8)
      (checkChain_take _ _ turnCheckpoints_check 8)).1
  rw [← redirected_eq, run_add, ← firstTurnCut_state, show 545 = 512 + 33 by rfl,
    run_add, checkpoint, ← Frame.replay_state]
  change diagonal (cut.replay 33).pos = 19
  unfold cut
  decide +kernel

theorem delayedTurnSeed_support (j : ℕ) :
    ∃ cells : Finset Point, cells.card ≤ 16 ∧
      ∀ p : Point, (delayedTurnSeed j).board p = true ↔ p ∈ cells := by
  let cells := insert (delayedBlackCell j) seedFrame.paint.toFinset
  have hcount : seedFrame.paint.toFinset.card = 15 := by decide
  have hbound : cells.card ≤ 16 := (Finset.card_insert_le _ _).trans (by rw [hcount])
  refine ⟨cells, hbound, ?_⟩
  intro p
  change (if p = delayedBlackCell j then true else seedFrame.paint.contains p) = true ↔
    p ∈ cells
  by_cases eq : p = delayedBlackCell j <;> simp [cells, eq, List.contains_iff_mem]

theorem crossingHighwaySeed_initial_virgin : Virgin diagonalHom crossingHighwaySeed :=
  whiteAhead_virgin diagonalHom seedFrame initialWhite

theorem crossingHighwaySeed_first_block_level (n : ℕ) (hn : n < 104) :
    diagonal (run crossingHighwaySeed n).pos < 4 := by
  have h : ∀ r : Fin 104, diagonal (replay r.val).pos < 4 := by decide +kernel
  rw [← replay_state]
  exact h ⟨n, hn⟩

theorem crossingHighwaySeed_first_block_lower (n : ℕ) (hn : n < 104) :
    -6 ≤ diagonal (run crossingHighwaySeed n).pos := by
  have h : ∀ r : Fin 104, -6 ≤ diagonal (replay r.val).pos := by decide +kernel
  rw [← replay_state]
  exact h ⟨n, hn⟩

theorem crossingHighwaySeed_low :
    diagonal (run crossingHighwaySeed 54).pos = -6 := by
  rw [← replay_state]
  change diagonal (replay 54).pos = -6
  decide +kernel

end Langton
