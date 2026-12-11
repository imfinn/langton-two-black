import Langton.Escape

/-! The localized integer clock of Hao Ke, *An Ant on the Clock* (2026),
Sections 2–3. The clock uses only cells in the confinement region, so the
exterior colouring and the total support of the board can be arbitrary.
Reference: https://doi.org/10.5281/zenodo.23675963 -/

namespace Langton

/-- The diagonal coordinate x+y. -/
def diagonal (p : Point) : ℤ := p.1 + p.2

private def parity (p : Point) : Bool := decide (diagonal p % 2 = 0)

private def horizontal : Dir → Bool
  | .east | .west => true
  | .north | .south => false

private def increasing : Dir → Bool
  | .east | .north => true
  | .west | .south => false

private def phase (c : State) : Bool := parity c.pos != horizontal c.dir

private theorem parity_move (p : Point) (d : Dir) :
    parity (p + vec d) = !parity p := by
  cases d <;>
    simp only [parity, ← decide_not, decide_eq_decide, diagonal, vec, Prod.fst_add,
      Prod.snd_add] <;>
    omega

private theorem horizontal_turn (b : Bool) (d : Dir) :
    horizontal (turn b d) = !horizontal d := by
  cases b <;> cases d <;> rfl

private theorem phase_step (c : State) : phase (step c) = phase c := by
  change (parity (c.pos + vec (turn (c.board c.pos) c.dir)) !=
    horizontal (turn (c.board c.pos) c.dir)) = (parity c.pos != horizontal c.dir)
  rw [parity_move, horizontal_turn]
  cases parity c.pos <;> cases horizontal c.dir <;> rfl

private theorem phase_run (c : State) (n : ℕ) : phase (run c n) = phase c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, phase_step, ih]

private theorem diagonal_move (p : Point) (d : Dir) :
    diagonal (p + vec d) = diagonal p + (if increasing d then 1 else -1) := by
  cases d <;> simp [diagonal, vec, increasing] <;> ring

private theorem diagonal_step (c : State) (center : ℤ) :
    diagonal (step c).pos - center =
      diagonal c.pos - center + (if increasing (step c).dir then 1 else -1) := by
  change diagonal (c.pos + vec (step c).dir) - center = _
  rw [diagonal_move]
  ring

/-- Half the colour weight, namely (3^r - 1) / 2. -/
private def weight : ℕ → ℤ
  | 0 => 0
  | r+1 => 3 * weight r + 1

private theorem weight_nonneg (r : ℕ) : 0 ≤ weight r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [weight]; omega

private theorem weight_mono : Monotone weight := by
  apply monotone_nat_of_le_succ
  intro r
  have h := weight_nonneg r
  simp only [weight]
  omega

private theorem twice_weight (r : ℕ) : 2 * weight r + 1 = (3 : ℤ)^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [weight, pow_succ, ← ih]
    ring

private def headCorrection : ℤ → Bool → ℤ
  | .ofNat r, forward => if forward then weight r else -3 * weight r
  | .negSucc r, forward => if forward then -3 * weight (r+1) else weight (r+1)

private theorem head_bounds (s : ℤ) (e : Bool) :
    -3 * weight s.natAbs ≤ headCorrection s e ∧
      headCorrection s e ≤ weight s.natAbs := by
  have h := weight_nonneg s.natAbs
  cases s <;> cases e <;> change 0 ≤ weight _ at h <;>
    simp [headCorrection] at h ⊢ <;> omega

private theorem head_reflect (s : ℤ) (e : Bool) :
    headCorrection (-s) (!e) = headCorrection s e := by
  cases s with
  | ofNat r => cases r <;> cases e <;> rfl
  | negSucc r => cases e <;> rfl

private theorem head_advance (s : ℤ) :
    headCorrection (s + 1) true - headCorrection s true = 2 * weight s.natAbs + 1 := by
  cases s with
  | ofNat r =>
    change weight (r+1) - weight r = 2 * weight r + 1
    simp only [weight]
    ring
  | negSucc r =>
    cases r with
    | zero => decide
    | succ r =>
      change -3 * weight (r+1) - (-3 * weight (r+1+1)) = 2 * weight (r+1+1) + 1
      simp only [weight]
      ring

private theorem head_move (s : ℤ) (e : Bool) :
    headCorrection (s + (if e then 1 else -1)) e - headCorrection s e =
      2 * weight s.natAbs + 1 := by
  cases e with
  | true => exact head_advance s
  | false =>
    have h := head_advance (-s)
    rw [Int.natAbs_neg] at h
    have reflect (x : ℤ) : headCorrection (-x) false = headCorrection x true :=
      head_reflect x true
    change headCorrection (s + -1) false - headCorrection s false = _
    have hs : s + -1 = -(-s + 1) := by ring
    rw [hs, reflect]
    rw [← reflect (-s), neg_neg] at h
    exact h

private def inkCharge (checkerboard : Bool) (center : ℤ) (p : Point) (b : Bool) : ℤ :=
  if b then
    (if checkerboard = parity p then -2 else 2) * weight (diagonal p - center).natAbs
  else 0

private theorem ink_flip (c : State) (center : ℤ) :
    inkCharge (phase c) center c.pos (!(c.board c.pos)) -
      inkCharge (phase c) center c.pos (c.board c.pos) =
      if increasing (step c).dir = increasing c.dir
      then -2 * weight (diagonal c.pos - center).natAbs
      else 2 * weight (diagonal c.pos - center).natAbs := by
  cases h : c.dir <;> cases b : c.board c.pos <;> cases p : parity c.pos <;>
    simp [inkCharge, phase, step, h, b, p, turn, left, right, horizontal, increasing]

private def field (cells : Finset Point) (center : ℤ) (c : State) : ℤ :=
  ∑ p ∈ cells, inkCharge (phase c) center p (c.board p)

private theorem field_step (cells : Finset Point) (center : ℤ) (c : State)
    (hpos : c.pos ∈ cells) :
    field cells center (step c) - field cells center c =
      if increasing (step c).dir = increasing c.dir
      then -2 * weight (diagonal c.pos - center).natAbs
      else 2 * weight (diagonal c.pos - center).natAbs := by
  unfold field
  rw [phase_step, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem c.pos hpos]
  · simpa only [step, if_pos rfl] using (ink_flip c center)
  · intro p _ hp
    simp [step, hp]

private theorem field_step_outside (cells : Finset Point) (center : ℤ) (c : State)
    (hpos : c.pos ∉ cells) : field cells center (step c) = field cells center c := by
  unfold field
  rw [phase_step]
  apply Finset.sum_congr rfl
  intro z hz
  have hne : z ≠ c.pos := fun h => hpos (h ▸ hz)
  simp [step, hne]

private theorem field_range (cells : Finset Point) (center : ℤ) (c d : State)
    (hphase : phase d = phase c) :
    field cells center d - field cells center c ≤
      ∑ p ∈ cells, 2 * weight (diagonal p - center).natAbs := by
  unfold field
  rw [hphase, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p _
  have hp := weight_nonneg (diagonal p - center).natAbs
  unfold inkCharge
  cases c.board p <;> cases d.board p <;>
    by_cases h : phase c = parity p <;> simp [h] <;> omega

private def clock (cells : Finset Point) (center : ℤ) (c : State) : ℤ :=
  field cells center c +
    headCorrection (diagonal c.pos - center) (increasing c.dir)

private theorem clock_step (cells : Finset Point) (center : ℤ) (c : State)
    (hpos : c.pos ∈ cells) : 1 ≤ clock cells center (step c) - clock cells center c := by
  let s := diagonal c.pos - center
  let e := increasing c.dir
  let e' := increasing (step c).dir
  have hfield := field_step cells center c hpos
  change _ = (if e' = e then -2 * weight s.natAbs else 2 * weight s.natAbs) at hfield
  have hs : diagonal (step c).pos - center = s + (if e' then 1 else -1) :=
    diagonal_step c center
  have move := head_move s e'
  unfold clock
  rw [hs]
  change 1 ≤ _ + headCorrection (s + (if e' then 1 else -1)) e' -
    (_ + headCorrection s e)
  by_cases h : e' = e
  · rw [if_pos h] at hfield
    rw [h] at move ⊢
    linarith only [hfield, move]
  · rw [if_neg h] at hfield
    linarith only [hfield, move, (head_bounds s e').1, (head_bounds s e).2]

private theorem clock_run (cells : Finset Point) (center : ℤ) (c : State) (n : ℕ)
    (inside : ∀ t < n, (run c t).pos ∈ cells) :
    (n : ℤ) ≤ clock cells center (run c n) - clock cells center c := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h := ih (fun t ht => inside t (by omega))
    have hstep := clock_step cells center (run c n) (inside n (by omega))
    change 1 ≤ clock cells center (run c (n+1)) - clock cells center (run c n) at hstep
    omega

private theorem clock_range (cells : Finset Point) (center : ℤ) (c d : State) (r : ℕ)
    (hphase : phase d = phase c) (hc : (diagonal c.pos - center).natAbs ≤ r)
    (hd : (diagonal d.pos - center).natAbs ≤ r) :
    clock cells center d - clock cells center c ≤
      (∑ p ∈ cells, 2 * weight (diagonal p - center).natAbs) + 4 * weight r := by
  have lower := (head_bounds (diagonal c.pos - center) (increasing c.dir)).1
  have upper := (head_bounds (diagonal d.pos - center) (increasing d.dir)).2
  unfold clock
  linarith only [field_range cells center c d hphase, lower, upper, weight_mono hc, weight_mono hd]

private def diagonalWeight (i j : ℕ) : ℤ := 2 * weight ((i : ℤ) - (j : ℤ)).natAbs

private theorem diagonalWeight_self (i : ℕ) : diagonalWeight i i = 0 := by
  simp [diagonalWeight, weight]

private theorem diagonalWeight_comm (i j : ℕ) : diagonalWeight i j = diagonalWeight j i := by
  unfold diagonalWeight
  rw [← neg_sub, Int.natAbs_neg]

private def squareWeight (side : ℕ) : ℤ :=
  ∑ i ∈ Finset.range side, ∑ j ∈ Finset.range side, diagonalWeight i j

private theorem edge_weight (n : ℕ) :
    (∑ i ∈ Finset.range n, diagonalWeight n i) =
      ∑ i ∈ Finset.range n, 2 * weight (i+1) := calc
  _ = ∑ i ∈ Finset.range n, 2 * weight ((n-1-i)+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hcast : (n : ℤ) - (i : ℤ) = ((n-i : ℕ) : ℤ) := by omega
    unfold diagonalWeight
    rw [hcast, Int.natAbs_ofNat, show n-i = (n-1-i)+1 by omega]
  _ = _ := Finset.sum_range_reflect (fun i => 2 * weight (i+1)) n

/-- Add the last row and the last column. Their common corner has zero weight. -/
private theorem squareWeight_succ (n : ℕ) :
    squareWeight (n+1) = squareWeight n + 2 * (∑ i ∈ Finset.range n, diagonalWeight n i) := by
  unfold squareWeight
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, diagonalWeight_self, add_zero]
  have h : (∑ i ∈ Finset.range n, diagonalWeight i n) =
      ∑ i ∈ Finset.range n, diagonalWeight n i :=
    Finset.sum_congr rfl (fun i _ => diagonalWeight_comm i n)
  rw [h]
  ring

private theorem edge_weight_sum (n : ℕ) :
    4 * (∑ i ∈ Finset.range n, 2 * weight (i+1)) + 4 * (n : ℤ) + 6 =
      2 * (3 : ℤ)^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ]
    have hw := twice_weight (n+1)
    linarith only [ih, hw]

private theorem squareWeight_formula (side : ℕ) :
    2 * squareWeight side + 2 * (side : ℤ)^2 + 4 * (side : ℤ) + 3 =
      (3 : ℤ)^(side+1) := by
  induction side with
  | zero => norm_num [squareWeight]
  | succ n ih =>
    rw [squareWeight_succ, edge_weight, Nat.cast_succ, pow_succ (3 : ℤ) (n+1)]
    have edge := edge_weight_sum n
    nlinarith only [ih, edge]

/-- Index the second coordinate in descending order, so the diagonal offset is i-j. -/
private def squareIndex (origin : Point) (r : ℕ) : ℕ × ℕ ↪ Point where
  toFun ij := (origin.1 - (r : ℤ) + (ij.1 : ℤ), origin.2 + (r : ℤ) - (ij.2 : ℤ))
  inj' := by
    intro a b h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change origin.1 - (r : ℤ) + (a.1 : ℤ) = origin.1 - (r : ℤ) + (b.1 : ℤ) at hx
    change origin.2 + (r : ℤ) - (a.2 : ℤ) = origin.2 + (r : ℤ) - (b.2 : ℤ) at hy
    exact Prod.ext (by omega) (by omega)

private def square (origin : Point) (r : ℕ) : Finset Point :=
  ((Finset.range (2*r+1)) ×ˢ (Finset.range (2*r+1))).map (squareIndex origin r)

private theorem weight_in_square (origin : Point) (r : ℕ) :
    (∑ p ∈ square origin r, 2 * weight (diagonal p - diagonal origin).natAbs) =
      squareWeight (2*r+1) := by
  rw [square, Finset.sum_map, Finset.sum_product]
  unfold squareWeight
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : diagonal (squareIndex origin r (i,j)) - diagonal origin = (i : ℤ) - (j : ℤ) := by
    simp [diagonal, squareIndex]
    ring
  simp only [diagonalWeight, h]

private theorem head_mem_square (c : State) (n r : ℕ) (h : escapeRadius c n ≤ r) :
    (run c n).pos ∈ square c.pos r := by
  let p := (run c n).pos
  have hproj (a : Dir) : project a (relPos c n) ≤ (r : ℤ) :=
    (project_relPos_le_escapeRadius c n a).trans (by exact_mod_cast h)
  have he := hproj .east
  have hw := hproj .west
  have hn := hproj .north
  have hs := hproj .south
  change p.1 - c.pos.1 ≤ (r : ℤ) at he
  change -(p.1 - c.pos.1) ≤ (r : ℤ) at hw
  change p.2 - c.pos.2 ≤ (r : ℤ) at hn
  change -(p.2 - c.pos.2) ≤ (r : ℤ) at hs
  let i := (p.1 - (c.pos.1 - (r : ℤ))).toNat
  let j := (c.pos.2 + (r : ℤ) - p.2).toNat
  have hi : (i : ℤ) = p.1 - (c.pos.1 - (r : ℤ)) := Int.toNat_of_nonneg (by omega)
  have hj : (j : ℤ) = c.pos.2 + (r : ℤ) - p.2 := Int.toNat_of_nonneg (by omega)
  apply Finset.mem_map.mpr
  refine ⟨(i,j), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_range.mpr (by change i < _; omega)
  · exact Finset.mem_range.mpr (by change j < _; omega)
  · apply Prod.ext
    · change c.pos.1 - (r : ℤ) + (i : ℤ) = p.1
      omega
    · change c.pos.2 + (r : ℤ) - (j : ℤ) = p.2
      omega

private theorem head_diagonal_bound (c : State) (n r : ℕ) (h : escapeRadius c n ≤ r) :
    (diagonal (run c n).pos - diagonal c.pos).natAbs ≤ 2*r := by
  have hx : (relPos c n).1.natAbs ≤ r := (le_max_left _ _).trans h
  have hy : (relPos c n).2.natAbs ≤ r := (le_max_right _ _).trans h
  have hsum : diagonal (run c n).pos - diagonal c.pos =
      (relPos c n).1 + (relPos c n).2 := by
    simp [diagonal, relPos]
    ring
  rw [hsum]
  exact (Int.natAbs_add_le _ _).trans (by omega)

private theorem time_inside_square (c : State) (n r : ℕ)
    (h : ∀ t ≤ n, escapeRadius c t ≤ r) :
    (n : ℤ) ≤ squareWeight (2*r+1) + 4 * weight (2*r) := by
  have grow := clock_run (square c.pos r) (diagonal c.pos) c n
    (fun t ht => head_mem_square c t r (h t ht.le))
  have range := clock_range (square c.pos r) (diagonal c.pos) c (run c n) (2*r)
    (phase_run c n) (by simp) (head_diagonal_bound c n r (h n le_rfl))
  rw [weight_in_square] at range
  exact grow.trans range

/-- Ke's square exit bound for an odd side length, written in terms of the radius. -/
def squareEscapeTimeBound (r : ℕ) : ℕ :=
  (13 * 3^(2*r) - (2*(2*r+1)^2 + 4*(2*r+1) + 5)) / 2

private theorem squareEscapeTimeBound_eq (r : ℕ) :
    (squareEscapeTimeBound r : ℤ) = squareWeight (2*r+1) + 4 * weight (2*r) + 1 := by
  let bound := squareWeight (2*r+1) + 4 * weight (2*r) + 1
  have hbound : 0 ≤ bound := by
    have hs : 0 ≤ squareWeight (2*r+1) := by
      unfold squareWeight diagonalWeight
      exact Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (weight_nonneg _)
    have hw := weight_nonneg (2*r)
    dsimp only [bound]
    omega
  have hsum := squareWeight_formula (2*r+1)
  rw [pow_succ (3 : ℤ) (2*r+1), pow_succ (3 : ℤ) (2*r)] at hsum
  have heq : 2 * bound + (2 * ((2*r+1 : ℕ) : ℤ)^2 + 4 * ((2*r+1 : ℕ) : ℤ) + 5) =
      13 * (3 : ℤ)^(2*r) := by
    dsimp [bound]
    linarith only [hsum, twice_weight (2*r)]
  rw [← Int.toNat_of_nonneg hbound] at heq
  have hnat : 2 * bound.toNat + (2*(2*r+1)^2 + 4*(2*r+1) + 5) = 13 * 3^(2*r) := by
    exact_mod_cast heq
  change (squareEscapeTimeBound r : ℤ) = bound
  have htime : squareEscapeTimeBound r = bound.toNat := by
    unfold squareEscapeTimeBound
    omega
  rw [htime, Int.toNat_of_nonneg hbound]

/-- Every board escapes the square of radius r around the initial head by
the stated exponential time. The bound counts the exit move. -/
theorem exits_square_by (c : State) (r : ℕ) :
    ∃ n ≤ squareEscapeTimeBound r, r < escapeRadius c n := by
  by_contra h
  have inside (t : ℕ) (ht : t ≤ squareEscapeTimeBound r) : escapeRadius c t ≤ r :=
    le_of_not_gt (fun outside => h ⟨t, ht, outside⟩)
  have bound := time_inside_square c (squareEscapeTimeBound r) r inside
  rw [squareEscapeTimeBound_eq] at bound
  omega

/-- The head trajectory is unbounded, even for an infinite initial board. -/
theorem escapeRadius_unbounded (c : State) : ∀ r : ℕ, ∃ n, r < escapeRadius c n := by
  intro r
  obtain ⟨n, _, hn⟩ := exits_square_by c r
  exact ⟨n, hn⟩

private theorem reaches_radius (c : State) (r : ℕ) : ∃ n, r ≤ escapeRadius c n := by
  obtain ⟨n, hn⟩ := escapeRadius_unbounded c r
  exact ⟨n, hn.le⟩

/-- First time the head reaches sup-norm distance at least r. -/
noncomputable def firstRadiusTime (c : State) (r : ℕ) : ℕ :=
  Nat.find (reaches_radius c r)

theorem firstRadiusTime_reaches (c : State) (r : ℕ) : r ≤ escapeRadius c (firstRadiusTime c r) :=
  Nat.find_spec (reaches_radius c r)

theorem before_firstRadiusTime {c : State} {r t : ℕ} (ht : t < firstRadiusTime c r) :
    escapeRadius c t < r :=
  lt_of_not_ge (Nat.find_min (reaches_radius c r) ht)

theorem firstRadiusTime_le {c : State} {r t : ℕ} (h : r ≤ escapeRadius c t) :
    firstRadiusTime c r ≤ t :=
  Nat.find_min' (reaches_radius c r) h

theorem linearlyReachesLargeRadii_iff_firstRadiusTime (c : State) :
    LinearlyReachesLargeRadii c ↔
      ∃ A : ℕ, 0 < A ∧ ∀ r₀ : ℕ, ∃ r ≥ r₀, firstRadiusTime c r ≤ A*r := by
  constructor
  · rintro ⟨A, hA, reach⟩
    refine ⟨A, hA, fun r₀ => ?_⟩
    obtain ⟨r, hr, t, ht, hreach⟩ := reach r₀
    exact ⟨r, hr, (firstRadiusTime_le hreach).trans ht⟩
  · rintro ⟨A, hA, reach⟩
    refine ⟨A, hA, fun r₀ => ?_⟩
    obtain ⟨r, hr, ht⟩ := reach r₀
    exact ⟨r, hr, firstRadiusTime c r, ht, firstRadiusTime_reaches c r⟩

theorem natAbs_le_iff_bounds (s : ℤ) (w : ℕ) :
    s.natAbs ≤ w ↔ -(w : ℤ) ≤ s ∧ s ≤ (w : ℤ) := by
  have hneg : -s ≤ (s.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -s))
  have hpos : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
  constructor
  · intro hw
    omega
  · rintro ⟨lo, hi⟩
    by_cases hs : 0 ≤ s
    · have eq := Int.natAbs_of_nonneg hs
      omega
    · have eq := Int.natAbs_of_nonneg (a := -s) (by omega)
      rw [Int.natAbs_neg] at eq
      omega

private def diagonalBand (origin : Point) (r : ℕ) (center : ℤ) (w : ℕ) : Finset Point :=
  (square origin r).filter fun p => (diagonal p - center).natAbs ≤ w

private theorem card_diagonalBand (origin : Point) (r : ℕ) (center : ℤ) (w : ℕ) :
    (diagonalBand origin r center w).card ≤ (2*r+1)*(2*w+1) := by
  let index (p : Point) :=
    ((p.1 - origin.1 + (r : ℤ)).toNat, (diagonal p - center + (w : ℤ)).toNat)
  have offsets (p : Point) (hp : p ∈ diagonalBand origin r center w) :
      0 ≤ p.1 - origin.1 + (r : ℤ) ∧ p.1 - origin.1 + (r : ℤ) ≤ 2*(r : ℤ) ∧
      0 ≤ diagonal p - center + (w : ℤ) ∧ diagonal p - center + (w : ℤ) ≤ 2*(w : ℤ) := by
    obtain ⟨inside, strip⟩ := Finset.mem_filter.mp hp
    obtain ⟨ij, hij, eq⟩ := Finset.mem_map.mp inside
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    have hx := congrArg Prod.fst eq
    change origin.1 - (r : ℤ) + (ij.1 : ℤ) = p.1 at hx
    obtain ⟨lo, hi'⟩ := (natAbs_le_iff_bounds _ _).1 strip
    omega
  suffices h : (diagonalBand origin r center w).card ≤
      ((Finset.range (2*r+1)) ×ˢ (Finset.range (2*w+1))).card by simpa using h
  refine Finset.card_le_card_of_injOn index ?_ ?_
  · intro p hp
    obtain ⟨hx, hx', hy, hy'⟩ := offsets p hp
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (by dsimp [index]; omega),
      Finset.mem_range.mpr (by dsimp [index]; omega)⟩
  · intro p hp q hq eq
    obtain ⟨hpx, _, hpy, _⟩ := offsets p hp
    obtain ⟨hqx, _, hqy, _⟩ := offsets q hq
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    dsimp only [index, diagonal] at hx hy hpy hqy
    exact Prod.ext (by omega) (by omega)

/-- Outside the strip, keep the head term at its value on the exit move. -/
private def bandHead (w : ℕ) (s : ℤ) (e : Bool) : ℤ :=
  if s.natAbs ≤ w then headCorrection s e else weight (w+1)

private theorem bandHead_bounds (w : ℕ) (s : ℤ) (e : Bool) :
    -3 * weight w ≤ bandHead w s e ∧ bandHead w s e ≤ weight (w+1) := by
  unfold bandHead
  split
  · rename_i h
    have hlow := (head_bounds s e).1
    have hhigh := (head_bounds s e).2
    have hweight := weight_mono h
    have hweight' : weight w ≤ weight (w+1) := weight_mono (Nat.le_succ w)
    omega
  · have h₀ := weight_nonneg w
    have h₁ := weight_nonneg (w+1)
    omega

private theorem bandHead_after_inside (w : ℕ) (s : ℤ) (e : Bool) (hin : s.natAbs ≤ w) :
    bandHead w (s + (if e then 1 else -1)) e =
      headCorrection (s + (if e then 1 else -1)) e := by
  by_cases hnext : (s + (if e then 1 else -1)).natAbs ≤ w
  · simp only [bandHead, if_pos hnext]
  · simp only [bandHead, if_neg hnext]
    obtain ⟨lo, hi⟩ := (natAbs_le_iff_bounds s w).1 hin
    cases e with
    | false =>
      change ¬(s + -1).natAbs ≤ w at hnext
      have out : s + -1 = Int.negSucc w := by
        rw [Int.negSucc_eq]
        by_contra he
        apply hnext
        exact (natAbs_le_iff_bounds _ _).2 ⟨by omega, by omega⟩
      change weight (w+1) = headCorrection (s + -1) false
      rw [out]
      rfl
    | true =>
      change ¬(s + 1).natAbs ≤ w at hnext
      have out : s + 1 = (↑(w+1 : ℕ) : ℤ) := by
        push_cast
        by_contra he
        apply hnext
        exact (natAbs_le_iff_bounds _ _).2 ⟨by omega, by omega⟩
      change weight (w+1) = headCorrection (s+1) true
      rw [out]
      rfl

private def bandClock (cells : Finset Point) (center : ℤ) (w : ℕ) (c : State) : ℤ :=
  field cells center c + bandHead w (diagonal c.pos - center) (increasing c.dir)

private theorem bandClock_step_inside (cells : Finset Point) (center : ℤ) (w : ℕ)
    (c : State) (hmem : c.pos ∈ cells) (hin : (diagonal c.pos - center).natAbs ≤ w) :
    1 ≤ bandClock cells center w (step c) - bandClock cells center w c := by
  have after := bandHead_after_inside w (diagonal c.pos - center) (increasing (step c).dir) hin
  rw [← diagonal_step c center] at after
  unfold bandClock
  rw [after, bandHead, if_pos hin]
  exact clock_step cells center c hmem

private theorem bandClock_step_outside (cells : Finset Point) (center : ℤ) (w : ℕ)
    (c : State) (hmem : c.pos ∉ cells) (hout : ¬(diagonal c.pos - center).natAbs ≤ w) :
    -(if (diagonal (step c).pos - center).natAbs ≤ w then weight (w+1) + 3*weight w else 0) ≤
      bandClock cells center w (step c) - bandClock cells center w c := by
  unfold bandClock
  rw [field_step_outside cells center c hmem, bandHead, bandHead, if_neg hout]
  have lb := (head_bounds (diagonal (step c).pos - center) (increasing (step c).dir)).1
  split_ifs with hn
  · linarith only [lb, weight_mono hn]
  · simp

/-- Maximum drop of the strip clock on a return from outside. -/
def diagonalReturnCost (w : ℕ) : ℕ := 3^(w+1) - 2

private theorem diagonalReturnCost_cast (w : ℕ) :
    (diagonalReturnCost w : ℤ) = weight (w+1) + 3 * weight w := by
  have hp : 0 < (3 : ℕ)^w := by positivity
  have hpow : 2 ≤ (3 : ℕ)^(w+1) := by rw [pow_succ]; omega
  rw [diagonalReturnCost, Nat.cast_sub hpow]
  push_cast
  have eq := twice_weight (w+1)
  simp only [weight] at eq ⊢
  omega

/-- Count one for each step starting outside the strip |x+y-center| ≤ w,
and add the return cost on each step from outside back into it. -/
def diagonalExcursionCost (c : State) (center : ℤ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    diagonalExcursionCost c center w n +
      if (diagonal (run c n).pos - center).natAbs ≤ w then 0
      else 1 + if (diagonal (run c (n+1)).pos - center).natAbs ≤ w
        then diagonalReturnCost w else 0

/-- An upper bound on the range of the strip clock in a square of radius r. -/
def diagonalBandCapacity (w r : ℕ) : ℕ :=
  (3^w - 1) * (2*r+1) * (2*w+1) + diagonalReturnCost w

private theorem bandClock_range (origin : Point) (r : ℕ) (center : ℤ) (w : ℕ) (c d : State)
    (hphase : phase d = phase c) :
    bandClock (diagonalBand origin r center w) center w d -
      bandClock (diagonalBand origin r center w) center w c ≤ (diagonalBandCapacity w r : ℤ) := by
  let cells := diagonalBand origin r center w
  have hweights :
      (∑ p ∈ cells, 2 * weight (diagonal p - center).natAbs) ≤
        2 * weight w * (((2*r+1)*(2*w+1) : ℕ) : ℤ) := calc
    _ ≤ ∑ _p ∈ cells, 2 * weight w := by
      apply Finset.sum_le_sum
      intro p hp
      have inside : (diagonal p - center).natAbs ≤ w := (Finset.mem_filter.mp hp).2
      exact mul_le_mul_of_nonneg_left (weight_mono inside) (by decide)
    _ = 2 * weight w * (cells.card : ℤ) := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · exact_mod_cast card_diagonalBand origin r center w
      · have h := weight_nonneg w
        omega
  have hcoef : (((3 : ℕ)^w - 1 : ℕ) : ℤ) = 2 * weight w := by
    have hp : 0 < (3 : ℕ)^w := by positivity
    rw [Nat.cast_sub (show 1 ≤ (3 : ℕ)^w by omega)]
    push_cast
    have eq := twice_weight w
    omega
  change bandClock cells center w d - bandClock cells center w c ≤ _
  unfold bandClock diagonalBandCapacity
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hcoef, diagonalReturnCost_cast]
  push_cast at hweights ⊢
  have lower := (bandHead_bounds w (diagonal c.pos - center) (increasing c.dir)).1
  have upper := (bandHead_bounds w (diagonal d.pos - center) (increasing d.dir)).2
  nlinarith only [field_range cells center c d hphase, hweights, lower, upper]

private theorem bandClock_run (c : State) (center : ℤ) (w r n : ℕ)
    (inside : ∀ t < n, escapeRadius c t ≤ r) :
    (n : ℤ) ≤ bandClock (diagonalBand c.pos r center w) center w (run c n) -
      bandClock (diagonalBand c.pos r center w) center w c +
        (diagonalExcursionCost c center w n : ℤ) := by
  let cells := diagonalBand c.pos r center w
  change (n : ℤ) ≤ bandClock cells center w (run c n) - bandClock cells center w c + _
  induction n with
  | zero => simp [run, diagonalExcursionCost]
  | succ n ih =>
    have prev := ih (fun t ht => inside t (by omega))
    by_cases hin : (diagonal (run c n).pos - center).natAbs ≤ w
    · have hmem : (run c n).pos ∈ cells :=
        Finset.mem_filter.mpr ⟨head_mem_square c n r (inside n (by omega)), hin⟩
      have inc := bandClock_step_inside cells center w (run c n) hmem hin
      change 1 ≤ bandClock cells center w (run c (n+1)) -
        bandClock cells center w (run c n) at inc
      simp only [diagonalExcursionCost, if_pos hin, Nat.add_zero, Nat.cast_succ]
      linarith only [prev, inc]
    · have hmem : (run c n).pos ∉ cells := fun h => hin (Finset.mem_filter.mp h).2
      have inc := bandClock_step_outside cells center w (run c n) hmem hin
      change -(if (diagonal (run c (n+1)).pos - center).natAbs ≤ w
        then weight (w+1) + 3*weight w else 0) ≤
          bandClock cells center w (run c (n+1)) - bandClock cells center w (run c n) at inc
      by_cases hreturn : (diagonal (run c (n+1)).pos - center).natAbs ≤ w
      · simp only [if_pos hreturn] at inc
        simp only [diagonalExcursionCost, if_neg hin, if_pos hreturn, Nat.cast_succ,
          Nat.cast_add, Nat.cast_one, diagonalReturnCost_cast]
        linarith only [prev, inc]
      · simp only [if_neg hreturn, neg_zero] at inc
        simp only [diagonalExcursionCost, if_neg hin, if_neg hreturn, Nat.cast_succ,
          Nat.add_zero, Nat.cast_add, Nat.cast_one]
        linarith only [prev, inc]

/-- A first-passage estimate valid for any board, strip center and width.
The range term is linear in radius at fixed width. -/
theorem firstRadiusTime_le_diagonal_excursion_cost (c : State) (center : ℤ) (w r : ℕ) :
    firstRadiusTime c r ≤ diagonalBandCapacity w r +
      diagonalExcursionCost c center w (firstRadiusTime c r) := by
  let t := firstRadiusTime c r
  have inside : ∀ i < t, escapeRadius c i ≤ r :=
    fun _ hi => (before_firstRadiusTime hi).le
  have grow := bandClock_run c center w r t inside
  have range := bandClock_range c.pos r center w c (run c t) (phase_run c t)
  have result : (t : ℤ) ≤ (diagonalBandCapacity w r : ℤ) +
      (diagonalExcursionCost c center w t : ℤ) := by linarith only [grow, range]
  exact_mod_cast result

/-- The full clock charges no excursion cost if the head begins and ends
in the strip and all paint outside it is restored at the first hit. -/
theorem firstRadiusTime_le_diagonal_capacity_of_paint_agrees (c : State) (center : ℤ)
    (w r : ℕ) (hstart : (diagonal c.pos - center).natAbs ≤ w)
    (hend : (diagonal (run c (firstRadiusTime c r)).pos - center).natAbs ≤ w)
    (restored : ∀ p : Point, w < (diagonal p - center).natAbs →
      (run c (firstRadiusTime c r)).board p = c.board p) :
    firstRadiusTime c r ≤ diagonalBandCapacity w r := by
  let t := firstRadiusTime c r
  let cells := square c.pos r
  let band := diagonalBand c.pos r center w
  have grow := clock_run cells center c t
    (fun i hi => head_mem_square c i r (before_firstRadiusTime hi).le)
  have hphase := phase_run c t
  have sameField : field cells center (run c t) - field cells center c =
      field band center (run c t) - field band center c := by
    unfold field
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    dsimp only [band, diagonalBand, cells]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : (diagonal p - center).natAbs ≤ w
    · simp only [if_pos hp]
    · have same : (run c t).board p = c.board p := restored p (lt_of_not_ge hp)
      simp only [if_neg hp, same, hphase, sub_self]
  have sameClock : clock cells center (run c t) - clock cells center c =
      bandClock band center w (run c t) - bandClock band center w c := by
    unfold clock bandClock bandHead
    rw [if_pos hstart, if_pos hend]
    linarith only [sameField]
  rw [sameClock] at grow
  exact_mod_cast grow.trans (bandClock_range c.pos r center w c (run c t) hphase)

private theorem diagonalBandCapacity_le_linear (w r : ℕ) (hr : 0 < r) :
    diagonalBandCapacity w r ≤
      (3 * ((3^w - 1)*(2*w+1) + diagonalReturnCost w)) * r := by
  let base := (3^w - 1)*(2*w+1)
  let fee := diagonalReturnCost w
  have fee_le : fee ≤ fee * (2*r+1) := Nat.le_mul_of_pos_right _ (by omega)
  calc
    diagonalBandCapacity w r = base * (2*r+1) + fee := by
      dsimp only [base, fee, diagonalBandCapacity]
      ring
    _ ≤ base * (2*r+1) + fee * (2*r+1) := Nat.add_le_add_left fee_le _
    _ = (base + fee) * (2*r+1) := (Nat.add_mul ..).symm
    _ ≤ (base + fee) * (3*r) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by dsimp only [base, fee]; ring

/-- A fixed fractional saving in the excursion charge on arbitrarily large
first passages gives a linear radius bound. The center may vary by passage. -/
theorem linear_radius_times_of_diagonal_excursion_saving (c : State) (w m : ℕ)
    (saving : ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ center : ℤ,
      m * diagonalExcursionCost c center w (firstRadiusTime c r) + firstRadiusTime c r ≤
        m * firstRadiusTime c r) : LinearlyReachesLargeRadii c := by
  apply (linearlyReachesLargeRadii_iff_firstRadiusTime c).2
  let A := 3 * ((3^w - 1)*(2*w+1) + diagonalReturnCost w)
  refine ⟨m*A+1, by omega, ?_⟩
  intro r₀
  obtain ⟨r, hr, center, hs⟩ := saving (max r₀ 1)
  refine ⟨r, (le_max_left _ _).trans hr, ?_⟩
  have hrpos : 0 < r := (le_max_right r₀ 1).trans hr
  have charge := Nat.mul_le_mul_left m (firstRadiusTime_le_diagonal_excursion_cost c center w r)
  rw [Nat.mul_add] at charge
  have hcapacity : diagonalBandCapacity w r ≤ A*r := diagonalBandCapacity_le_linear w r hrpos
  calc
    firstRadiusTime c r ≤ m * diagonalBandCapacity w r := by omega
    _ ≤ m*(A*r) := Nat.mul_le_mul_left m hcapacity
    _ ≤ (m*A+1)*r := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

/-- Only the steps before time T can incur a charge if the tail stays in the strip. -/
theorem diagonalExcursionCost_le_prefix_of_eventually_in_strip (c : State)
    (center : ℤ) (w T : ℕ)
    (inside : ∀ n ≥ T, (diagonal (run c n).pos - center).natAbs ≤ w) (t : ℕ) :
    diagonalExcursionCost c center w t ≤ diagonalExcursionCost c center w T := by
  let E := diagonalExcursionCost c center w T
  have constant : ∀ k : ℕ, diagonalExcursionCost c center w (T+k) = E := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ, diagonalExcursionCost, if_pos (inside (T+k) (by omega)), Nat.add_zero, ih]
  have monotone : Monotone (diagonalExcursionCost c center w) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [diagonalExcursionCost]
    exact Nat.le_add_right _ _
  by_cases h : t ≤ T
  · exact monotone h
  · have eq : T+(t-T) = t := by omega
    simpa only [eq] using (constant (t-T)).le

/-- An affine passage bound when the tail stays in the strip. -/
theorem firstRadiusTime_le_capacity_of_eventually_in_diagonal_strip (c : State)
    (center : ℤ) (w T r : ℕ)
    (inside : ∀ n ≥ T, (diagonal (run c n).pos - center).natAbs ≤ w) :
    firstRadiusTime c r ≤ diagonalBandCapacity w r + diagonalExcursionCost c center w T := by
  have budget := diagonalExcursionCost_le_prefix_of_eventually_in_strip
    c center w T inside (firstRadiusTime c r)
  exact (firstRadiusTime_le_diagonal_excursion_cost c center w r).trans
    (Nat.add_le_add_left budget _)

/-- A trajectory that eventually stays in a fixed diagonal strip has linear
first-passage times. The proof needs no initial support hypothesis. -/
theorem linear_radius_times_of_eventually_in_diagonal_strip (c : State) (center : ℤ) (w T : ℕ)
    (inside : ∀ n ≥ T, (diagonal (run c n).pos - center).natAbs ≤ w) :
    LinearlyReachesLargeRadii c := by
  apply (linearlyReachesLargeRadii_iff_firstRadiusTime c).2
  let A := 3 * ((3^w - 1)*(2*w+1) + diagonalReturnCost w)
  let E := diagonalExcursionCost c center w T
  refine ⟨A+E+1, by omega, ?_⟩
  intro r₀
  let r := max r₀ 1
  have hr : 1 ≤ r := le_max_right _ _
  have hcapacity : diagonalBandCapacity w r ≤ A*r := diagonalBandCapacity_le_linear w r hr
  have hE : E ≤ E*r := Nat.le_mul_of_pos_right _ hr
  refine ⟨r, le_max_left _ _, ?_⟩
  calc
    firstRadiusTime c r ≤ diagonalBandCapacity w r + E :=
      firstRadiusTime_le_capacity_of_eventually_in_diagonal_strip c center w T r inside
    _ ≤ A*r + E*r := Nat.add_le_add hcapacity hE
    _ = (A+E)*r := (Nat.add_mul ..).symm
    _ ≤ (A+E+1)*r := Nat.mul_le_mul_right _ (by omega)

/-- On a slow trajectory the charge approaches at least the full passage
time, uniformly in the strip center for each fixed width. -/
theorem large_diagonal_excursion_cost_of_not_linear (c : State) (w m : ℕ)
    (slow : ¬LinearlyReachesLargeRadii c) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ center : ℤ,
      m * firstRadiusTime c r <
        m * diagonalExcursionCost c center w (firstRadiusTime c r) + firstRadiusTime c r := by
  by_contra h
  push_neg at h
  exact slow (linear_radius_times_of_diagonal_excursion_saving c w m h)

private def reflectPoint (p : Point) : Point := (p.1, -p.2)

private theorem reflectPoint_involutive (p : Point) : reflectPoint (reflectPoint p) = p := by
  simp [reflectPoint]

private theorem reflectPoint_add (p q : Point) :
    reflectPoint (p+q) = reflectPoint p + reflectPoint q := by
  simp [reflectPoint, neg_add, add_comm]

private def reflectDir : Dir → Dir
  | .east => .east
  | .west => .west
  | .north => .south
  | .south => .north

private theorem reflect_vec (d : Dir) : reflectPoint (vec d) = vec (reflectDir d) := by
  cases d <;> rfl

private theorem reflect_turn (b : Bool) (d : Dir) :
    reflectDir (turn b d) = turn (!b) (reflectDir d) := by
  cases b <;> cases d <;> rfl

/-- A reflection reverses handedness. Complementing the board restores the rule. -/
private def reflected (c : State) : State :=
  ⟨fun p => !(c.board (reflectPoint p)), reflectPoint c.pos, reflectDir c.dir⟩

private theorem reflected_step (c : State) : reflected (step c) = step (reflected c) := by
  let h := turn (c.board c.pos) c.dir
  have readColor : (reflected c).board (reflected c).pos = !(c.board c.pos) := by
    change (!(c.board (reflectPoint (reflectPoint c.pos)))) = (!(c.board c.pos))
    rw [reflectPoint_involutive]
  have turnColor : turn ((reflected c).board (reflected c).pos) (reflected c).dir =
      reflectDir h := by
    rw [readColor]
    exact (reflect_turn (c.board c.pos) c.dir).symm
  change State.mk (fun z => !((step c).board (reflectPoint z))) (reflectPoint (c.pos + vec h))
    (reflectDir h) = State.mk
      (fun z => if z = (reflected c).pos then !((reflected c).board z) else (reflected c).board z)
      ((reflected c).pos + vec (turn ((reflected c).board (reflected c).pos) (reflected c).dir))
      (turn ((reflected c).board (reflected c).pos) (reflected c).dir)
  rw [turnColor, reflectPoint_add, reflect_vec]
  congr 1
  funext z
  have eq : reflectPoint z = c.pos ↔ z = reflectPoint c.pos := by
    constructor
    · intro hz
      simpa only [reflectPoint_involutive] using congrArg reflectPoint hz
    · intro hz
      rw [hz, reflectPoint_involutive]
  simp only [step, reflected, eq]
  split <;> simp

private theorem reflected_run (c : State) (n : ℕ) :
    reflected (run c n) = run (reflected c) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, reflected_step, ih, run]

private theorem reflected_radius (c : State) (n : ℕ) :
    escapeRadius (reflected c) n = escapeRadius c n := by
  have rel : relPos (reflected c) n = reflectPoint (relPos c n) := by
    unfold relPos
    rw [← reflected_run]
    apply Prod.ext
    · rfl
    · simp [reflected, reflectPoint, sub_eq_add_neg, add_comm]
  simp only [escapeRadius, rel, reflectPoint, Int.natAbs_neg]

/-- The same linear escape conclusion for a strip defined by x-y. -/
theorem linear_radius_times_of_eventually_in_antidiagonal_strip (c : State)
    (center : ℤ) (w T : ℕ)
    (inside : ∀ n ≥ T, ((run c n).pos.1 - (run c n).pos.2 - center).natAbs ≤ w) :
    LinearlyReachesLargeRadii c := by
  have reflectedInside (n : ℕ) (hn : T ≤ n) :
      (diagonal (run (reflected c) n).pos - center).natAbs ≤ w := by
    rw [← reflected_run]
    simpa only [diagonal, reflected, reflectPoint, sub_eq_add_neg] using inside n hn
  have linear := linear_radius_times_of_eventually_in_diagonal_strip
    (reflected c) center w T reflectedInside
  simpa only [LinearlyReachesLargeRadii, reflected_radius] using linear

end Langton
