import Langton.SquareTimeGrowth

/-!
# A two-coordinate clock for Langton's ant

Use integer coordinates relative to an arbitrary centre. Both axes carry
zero paint weight. Away from the axes the value attached to a directed
edge is determined by its two absolute distances from the centre, with the
coordinate of motion first. Crossing a site of odd parity must pay one
unit. Twice the resulting clock, plus the parity bit, pays at every move.
-/

namespace Langton.SquareTime

open Finset

private def bit (x y : ℕ) : ℤ := ((x+y)%2 : ℕ)

private lemma bit_swap (x y : ℕ) : bit x y = bit y x := by
  simp [bit, add_comm]

private lemma bit_bounds (x y : ℕ) : 0 ≤ bit x y ∧ bit x y ≤ 1 := by
  unfold bit
  omega

/-- The directed edge table. The first argument measures displacement along
the direction of motion. The second measures perpendicular displacement. -/
def G : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _+1, 0 => 0
  | 1, y+1 => bit 0 (y+1)
  | x+1+1, y+1 => G (x+1) (y+1) + 2 * G (y+1) (x+1) + 2 * bit (x+1) (y+1)
termination_by x y => x+y
decreasing_by all_goals omega

@[simp] lemma G_zero_left (y : ℕ) : G 0 y = 0 := by rw [G]
@[simp] lemma G_zero_right (x : ℕ) : G x 0 = 0 := by cases x <;> rw [G]

private lemma G_one_left (y : ℕ) : G 1 y = bit 0 y := by
  cases y
  · rw [G_zero_right]; decide
  · rw [G]

private lemma G_rec (x y : ℕ) :
    G (x+1+1) (y+1) = G (x+1) (y+1) + 2 * G (y+1) (x+1) + 2 * bit (x+1) (y+1) := by
  rw [G]

private lemma G_one_right (x : ℕ) : G (x+1) 1 = 2 * x + 1 := by
  induction x with
  | zero => rw [G_one_left]; decide
  | succ x ih =>
    rw [G_rec x 0, G_one_left, ih]
    unfold bit
    omega

/-- The factor of three in the square recurrence comes from eliminating
the transposed term in two successive applications of the edge rule. -/
lemma G_square (i j : ℕ) :
    G (i+1+1) (j+1+1) = G (i+1+1) (j+1) + G (i+1) (j+1+1) + 3 * G (i+1) (j+1) + 2 := by
  rw [G_rec i (j+1), G_rec j i, G_rec i j]
  unfold bit
  omega

lemma G_bounds (x y : ℕ) : 0 ≤ G x y ∧ 2 * G x y + 1 ≤ D x y := by
  cases x with
  | zero => simp
  | succ x =>
    cases y with
    | zero => simp
    | succ y =>
      induction x generalizing y with
      | zero =>
        rw [G_one_left, D_succ]
        have := bit_bounds 0 (y+1)
        have := D_pos (0+1) y
        simp only [D_zero_left]
        omega
      | succ x ih =>
        induction y with
        | zero =>
          rw [G_one_right, D_succ, D_zero_right, D_zero_right]
          have h := (ih 0).2
          rw [G_one_right] at h
          omega
        | succ y hy =>
          rw [G_square, D_succ]
          have := ih y
          have := ih (y+1)
          omega

/-- Absolute size of the flip contribution, before setting axis weights to zero. -/
private def fee (x y : ℕ) : ℤ := G x y + G y x + bit x y

private lemma fee_swap (x y : ℕ) : fee x y = fee y x := by
  unfold fee
  rw [bit_swap, add_comm (G x y)]

private lemma fee_nonneg (x y : ℕ) : 0 ≤ fee x y := by
  unfold fee
  have := G_bounds x y
  have := G_bounds y x
  have := bit_bounds x y
  omega

private def edge (x : ℤ) (y : ℕ) : ℤ :=
  if 0 < x then G x.natAbs y else -G (x.natAbs+1) y

private lemma edge_reverse (x : ℤ) (y : ℕ) : edge (x+1) y = -edge (-x) y := by
  unfold edge
  by_cases h : 0 ≤ x
  · rw [if_pos (by omega), if_neg (by omega), Int.natAbs_neg,
      show (x+1).natAbs = x.natAbs+1 by omega, neg_neg]
  · rw [if_neg (by omega), if_pos (by omega), Int.natAbs_neg,
      show (x+1).natAbs+1 = x.natAbs by omega]

private def amount (x y : ℤ) : ℤ := x.sign * y.sign * fee x.natAbs y.natAbs

private lemma swap_amount (x y : ℤ) : amount x y = amount y x := by
  unfold amount
  rw [fee_swap, mul_comm x.sign]

private lemma neg_amount (x y : ℤ) : amount (-x) y = -amount x y := by
  simp [amount, Int.sign_neg]

private lemma neg_amount' (x y : ℤ) : amount x (-y) = -amount x y := by
  simp [amount, Int.sign_neg]

/-- The one-site inequality, written symmetrically using the reverse of the
outgoing edge. At most one of the four sign patterns has slack. -/
private lemma local_price (x y : ℤ) :
    bit x.natAbs y.natAbs ≤ amount x y - edge x y.natAbs - edge y x.natAbs := by
  by_cases hx : x = 0
  · subst x
    simp [amount, edge, G_one_left]
  by_cases hy : y = 0
  · subst y
    simp [amount, edge, G_one_left, bit_swap _ 0]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x.natAbs = k+1 := ⟨x.natAbs-1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, y.natAbs = l+1 := ⟨y.natAbs-1, by omega⟩
  have := G_bounds (k+1) (l+1)
  have := G_bounds (l+1) (k+1)
  have := bit_bounds (k+1) (l+1)
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with u | u
  all_goals
    simp only [amount, edge, fee, hk, hl, G_rec k l, G_rec l k,
      bit_swap (l+1) (k+1), Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h, u]
    split_ifs <;> omega

private def parity (p : Point) : ℤ := bit p.1.natAbs p.2.natAbs

private lemma parity_move (p : Point) (d : Dir) : parity (p + vec d) = 1 - parity p := by
  cases d <;> simp only [parity, bit, vec, Prod.fst_add, Prod.snd_add, add_zero] <;> omega

private def axis : Dir → ℤ
  | .east | .west => 1
  | .north | .south => -1

private lemma axis_turn (b : Bool) (d : Dir) : axis (turn b d) = -axis d := by
  cases b <;> cases d <;> rfl

private def head (p : Point) : Dir → ℤ
  | .east => edge p.1 p.2.natAbs
  | .west => edge (-p.1) p.2.natAbs
  | .north => edge p.2 p.1.natAbs
  | .south => edge (-p.2) p.1.natAbs

private lemma head_after (p : Point) (d : Dir) :
    head (p + vec d) d =
      match d with
      | .east => -edge (-p.1) p.2.natAbs
      | .west => -edge p.1 p.2.natAbs
      | .north => -edge (-p.2) p.1.natAbs
      | .south => -edge p.2 p.1.natAbs := by
  cases d <;> simp [head, vec, neg_add, edge_reverse] <;>
    rw [add_comm (1:ℤ), edge_reverse, neg_neg]

private lemma site_step (p : Point) (d : Dir) (b : Bool) :
    parity p ≤ (if b then -1 else 1) * axis d * amount p.1 p.2 +
      head (p + vec (turn b d)) (turn b d) - head p d := by
  have h₀ := local_price p.1 p.2
  have h₁ := local_price (-p.1) p.2
  have h₂ := local_price p.1 (-p.2)
  have h₃ := local_price (-p.1) (-p.2)
  simp only [Int.natAbs_neg, neg_amount, neg_amount', neg_neg] at h₁ h₂ h₃
  rw [head_after]
  cases d <;> cases b <;> simp [parity, head, axis, turn, right, left] <;> omega

private def phase (o : Point) (s : State) : ℤ :=
  axis s.dir * (1 - 2 * parity (s.pos-o))

private lemma pos_move (o : Point) (s : State) :
    (step s).pos-o = (s.pos-o) + vec (turn (s.board s.pos) s.dir) := by
  change (s.pos + vec (turn (s.board s.pos) s.dir)) - o = _
  abel

private lemma phase_step (o : Point) (s : State) : phase o (step s) = phase o s := by
  unfold phase
  rw [pos_move, parity_move]
  change axis (turn _ _) * _ = _
  rw [axis_turn]
  ring

private lemma phase_run (o : Point) (s : State) (n : ℕ) : phase o (run s n) = phase o s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, phase_step, ih]

private def charge (o : Point) (s : State) (p : Point) : ℤ :=
  if s.board p then
    phase o s * (1 - 2 * parity (p-o)) * amount (p-o).1 (p-o).2
  else 0

private lemma charge_here (o : Point) (s : State) :
    charge o (step s) s.pos - charge o s s.pos =
      (if s.board s.pos then -1 else 1) * axis s.dir * amount (s.pos-o).1 (s.pos-o).2 := by
  have h : phase o s * (1 - 2 * parity (s.pos-o)) = axis s.dir := by
    have hp : parity (s.pos-o) = 0 ∨ parity (s.pos-o) = 1 := by
      unfold parity bit
      omega
    unfold phase
    rcases hp with hp | hp <;> rw [hp] <;> ring
  unfold charge
  rw [phase_step, h]
  cases hb : s.board s.pos <;> simp [step, hb]

private def field (o : Point) (cells : Finset Point) (s : State) : ℤ :=
  ∑ p ∈ cells, charge o s p

private lemma field_step (o : Point) (cells : Finset Point) (s : State) (h : s.pos ∈ cells) :
    field o cells (step s) - field o cells s =
      (if s.board s.pos then -1 else 1) * axis s.dir * amount (s.pos-o).1 (s.pos-o).2 := by
  unfold field
  rw [← sum_sub_distrib, sum_eq_single_of_mem s.pos h]
  · exact charge_here o s
  · intro p _ hp
    simp only [charge, phase_step]
    simp [step, hp]

/-- A localized additive clock. Its increase is certified at every step
starting inside the chosen set. There is no hypothesis on the exterior. -/
def clock (o : Point) (cells : Finset Point) (s : State) : ℤ :=
  2 * (field o cells s + head (s.pos-o) s.dir) + parity (s.pos-o)

theorem clock_step (o : Point) (cells : Finset Point) (s : State) (h : s.pos ∈ cells) :
    1 ≤ clock o cells (step s) - clock o cells s := by
  have ink := field_step o cells s h
  have move := site_step (s.pos-o) s.dir (s.board s.pos)
  unfold clock
  rw [pos_move, parity_move]
  change 1 ≤ 2 * (_ + head _ (turn (s.board s.pos) s.dir)) + _ - _
  omega

theorem clock_run (o : Point) (cells : Finset Point) (s : State) (n : ℕ)
    (stay : ∀ i < n, (run s i).pos ∈ cells) :
    (n : ℤ) ≤ clock o cells (run s n) - clock o cells s := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h := ih (fun i hi => stay i (by omega))
    have h' := clock_step o cells (run s n) (stay n (by omega))
    rw [run]
    omega

private lemma symmetric_bound (i j : ℕ) :
    5 * (G (i+1) (j+1) + G (j+1) (i+1) + 1) ≤ 3 * D (i+1) (j+1) := by
  induction i generalizing j with
  | zero =>
    rw [G_one_left, G_one_right, D_one]
    have := bit_bounds 0 (j+1)
    omega
  | succ i ih =>
    induction j with
    | zero =>
      rw [G_one_right, G_one_left, D_symm, D_one]
      have := bit_bounds 0 (i+1+1)
      omega
    | succ j hj =>
      rw [G_square i j, G_square j i, D_succ]
      have := ih j
      have := ih (j+1)
      omega

private lemma amount_bound (x y : ℤ) : 5 * |amount x y| ≤ 3 * D x.natAbs y.natAbs := by
  by_cases hx : x = 0
  · subst x
    simp [amount]
  by_cases hy : y = 0
  · subst y
    simp [amount]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, x.natAbs = i+1 := ⟨x.natAbs-1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, y.natAbs = j+1 := ⟨y.natAbs-1, by omega⟩
  have e : |amount x y| = fee x.natAbs y.natAbs := by
    unfold amount
    rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with u | u <;>
      simp [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h, u, abs_of_nonneg (fee_nonneg _ _)]
  rw [e, hi, hj, fee]
  have := symmetric_bound i j
  have := bit_bounds (i+1) (j+1)
  omega

private lemma phase_abs (o : Point) (s : State) : |phase o s| = 1 := by
  have hb : |1 - 2 * parity (s.pos-o)| = 1 := by
    have := bit_bounds (s.pos-o).1.natAbs (s.pos-o).2.natAbs
    unfold parity
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    omega
  rw [phase, abs_mul, hb]
  cases s.dir <;> simp [axis]

private lemma charge_bound (o : Point) (s : State) (n : ℕ) (p : Point) :
    5 * (charge o (run s n) p - charge o s p) ≤
      3 * D (p-o).1.natAbs (p-o).2.natAbs := by
  let a := amount (p-o).1 (p-o).2
  let b := phase o s * (1 - 2 * parity (p-o)) * a
  have hb : |b| = |a| := by
    have one : |1 - 2 * parity (p-o)| = 1 := by
      have := bit_bounds (p-o).1.natAbs (p-o).2.natAbs
      unfold parity
      rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
      omega
    simp only [b, abs_mul, phase_abs, one, one_mul]
  have le : charge o (run s n) p - charge o s p ≤ |a| := by
    unfold charge
    rw [phase_run]
    change (if (run s n).board p then b else 0) - (if s.board p then b else 0) ≤ |a|
    rw [← hb]
    split_ifs <;> first | exact le_abs_self _ | exact neg_le_abs _ | simp [le_abs_self, neg_le_abs]
  exact (mul_le_mul_of_nonneg_left le (by decide : (0:ℤ) ≤ 5)).trans (amount_bound _ _)

private lemma edge_bound {x : ℤ} {y r : ℕ} (hx : x.natAbs ≤ r) (hy : y ≤ r) :
    -D (r+1) r ≤ 2 * edge x y ∧ 2 * edge x y + 1 ≤ D r r := by
  have := D_mono hx hy
  have := D_mono (Nat.add_le_add_right hx 1) hy
  have := G_bounds x.natAbs y
  have := G_bounds (x.natAbs+1) y
  have := D_pos (r+1) r
  have := D_pos r r
  unfold edge
  split <;> omega

private lemma head_bound (p : Point) (d : Dir) (r : ℕ)
    (hx : p.1.natAbs ≤ r) (hy : p.2.natAbs ≤ r) :
    -D (r+1) r ≤ 2 * head p d + parity p ∧ 2 * head p d + parity p ≤ D r r := by
  have := bit_bounds p.1.natAbs p.2.natAbs
  have := edge_bound hx hy
  have := edge_bound hy hx
  have := edge_bound (x := -p.1) (by simpa using hx) hy
  have := edge_bound (x := -p.2) (by simpa using hy) hx
  cases d <;> simp only [head, parity] <;> omega

private def signed (b : Bool) (n : ℕ) : ℤ := if b then n else -(n : ℤ)

private lemma signed_abs (b : Bool) (n : ℕ) : (signed b n).natAbs = n := by
  cases b <;> simp [signed]

private lemma signed_repr (x : ℤ) : signed (decide (0 ≤ x)) x.natAbs = x := by
  unfold signed
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega

private def index (o : Point) (z : (Bool × Bool) × (ℕ × ℕ)) : Point :=
  o + (signed z.1.1 z.2.1, signed z.1.2 z.2.2)

private def cells (o : Point) (r : ℕ) : Finset Point :=
  ((univ : Finset (Bool × Bool)) ×ˢ (range (r+1) ×ˢ range (r+1))).image (index o)

private lemma mem_cells {o p : Point} {r : ℕ}
    (h : (p-o).1.natAbs ≤ r ∧ (p-o).2.natAbs ≤ r) : p ∈ cells o r := by
  refine mem_image.mpr ⟨((decide (0 ≤ (p-o).1), decide (0 ≤ (p-o).2)),
    ((p-o).1.natAbs, (p-o).2.natAbs)), ?_, ?_⟩
  · simpa [Nat.lt_succ_iff] using h
  · simp only [index, signed_repr, Prod.mk.eta]
    abel

private lemma sum_bound (o : Point) (r : ℕ) :
    (∑ p ∈ cells o r, D (p-o).1.natAbs (p-o).2.natAbs) ≤ D (r+1) (r+1) - 1 := by
  unfold cells
  apply (sum_image_le_of_nonneg (fun _ _ => (D_pos _ _).le)).trans
  simp only [sum_product, index, add_sub_cancel_left, signed_abs, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [D_sum]
  linarith

private lemma field_bound (s : State) (n : ℕ) (o : Point) (r : ℕ) :
    5 * (field o (cells o r) (run s n) - field o (cells o r) s) ≤
    3 * (D (r+1) (r+1) - 1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_bound o r) (by decide : (0:ℤ) ≤ 3))
  unfold field
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  exact sum_le_sum (fun p _ => charge_bound o s n p)

/-- Uniform confinement bound on any square of radius r. The head need
not start at its centre and the initial colouring can have infinite support. -/
theorem time_inside (s : State) (o : Point) (r n : ℕ)
    (stay : ∀ t ≤ n, ((run s t).pos-o).1.natAbs ≤ r ∧ ((run s t).pos-o).2.natAbs ≤ r) :
    5 * (n : ℤ) ≤ 6 * (D (r+1) (r+1) - 1) + 5 * (D r r + D (r+1) r) := by
  have start : (s.pos-o).1.natAbs ≤ r ∧ (s.pos-o).2.natAbs ≤ r := stay 0 (Nat.zero_le _)
  have finish := stay n le_rfl
  have h := clock_run o (cells o r) s n (fun i hi => mem_cells (stay i hi.le))
  unfold clock at h
  have lower := (head_bound _ s.dir r start.1 start.2).1
  have upper := (head_bound _ (run s n).dir r finish.1 finish.2).2
  linarith only [h, field_bound s n o r, lower, upper]

/-- A first exit time, counted through the move landing outside. -/
theorem exit_bound (s : State) (o : Point) (r t : ℕ)
    (stay : ∀ i < t, ((run s i).pos-o).1.natAbs ≤ r ∧ ((run s i).pos-o).2.natAbs ≤ r) :
    (t : ℤ) ≤ 15 * D r r := by
  have := D_pos r r
  cases t with
  | zero => omega
  | succ n =>
    have h := time_inside s o r n (fun i hi => stay i (Nat.lt_succ_of_le hi))
    have := D_diagonal r
    have := D_diag_succ_le r
    omega

end Langton.SquareTime
