import Langton.SquareTimeGrowth
import Langton.SquareStack

/-!
A lower bound on the range of any additive clock, not on escape times.
The clock may use a different real weight at every location, and a head
correction depending on the position and direction. Only one of the two
invariant checkerboard phases is needed. Each individual transition must
increase the clock by at least one.
-/

namespace Langton.ClockBarrier

open Finset SquareTime

/-- Signed values attached to the right and upper edge of each lattice point.
The sign is positive for an outgoing edge, negative for an incoming edge. -/
structure Flow where
  u : ℤ → ℤ → ℝ
  v : ℤ → ℤ → ℝ

namespace Flow

variable (f : Flow)

def dx (x y : ℤ) := f.u x y - f.u (x-1) y
def dy (x y : ℤ) := f.v x y - f.v x (y-1)
def total (x y : ℤ) := f.dx x y + f.dy x y

/-- These four inequalities come from adding pairs of updates with
opposite ink changes, first for each arrival and then for each departure. -/
structure Valid (x y : ℤ) : Prop where
  west : 2 ≤ f.dy x y - 2 * f.u (x-1) y
  east : 2 ≤ f.dy x y + 2 * f.u x y
  south : 2 ≤ f.dx x y - 2 * f.v x (y-1)
  north : 2 ≤ f.dx x y + 2 * f.v x y

def corners (m n : ℕ) : ℝ :=
  f.total (-m) (-n) + f.total (-m) (n+1) +
  (f.total (m+1) (-n) + f.total (m+1) (n+1))

private theorem line (g : ℤ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, ((g (-(i:ℤ)) - g (-i-1)) + (g (i+1) - g i)) =
      g m - g (-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, neg_add, ← sub_eq_add_neg]
    ring

private theorem lineX (y : ℤ) (m : ℕ) :
    ∑ i ∈ range m, (f.dx (-i) y + f.dx (i+1) y) = f.u m y - f.u (-m) y := by
  simpa only [dx, add_sub_cancel_right] using line (fun x => f.u x y) m

private theorem lineY (x : ℤ) (n : ℕ) :
    ∑ j ∈ range n, (f.dy x (-j) + f.dy x (j+1)) = f.v x n - f.v x (-n) := by
  simpa only [dy, add_sub_cancel_right] using line (f.v x) n

private theorem sideX (m n : ℕ)
    (h : ∀ x y : ℤ, -(m:ℤ) ≤ x → x ≤ m+1 → -(n:ℤ) ≤ y → y ≤ n+1 → f.Valid x y) :
    2 * (∑ i ∈ range m, ∑ j ∈ range n,
      ((f.dy (-i) (-j) + f.dy (-i) (j+1)) + (f.dy (i+1) (-j) + f.dy (i+1) (j+1)))) ≤
    f.u m (-n) - f.u (-m) (-n) + (f.u m (n+1) - f.u (-m) (n+1)) := by
  rw [← f.lineX, ← f.lineX (n+1), ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_add_distrib, f.lineY, f.lineY]
  have H (x : ℤ) (lo : -(m:ℤ) ≤ x) (up : x ≤ m+1) :
      2 * (f.v x n - f.v x (-n)) ≤ f.dx x (-n) + f.dx x (n+1) := by
    have b := (h x (-n) lo up (by omega) (by omega)).north
    have t := (h x (n+1) lo up (by omega) (by omega)).south
    rw [add_sub_cancel_right] at t
    linarith
  have := mem_range.mp hi
  linarith [H (-i) (by omega) (by omega), H (i+1) (by omega) (by omega)]

private theorem sideY (m n : ℕ)
    (h : ∀ x y : ℤ, -(m:ℤ) ≤ x → x ≤ m+1 → -(n:ℤ) ≤ y → y ≤ n+1 → f.Valid x y) :
    2 * (∑ i ∈ range m, ∑ j ∈ range n,
      ((f.dx (-i) (-j) + f.dx (i+1) (-j)) + (f.dx (-i) (j+1) + f.dx (i+1) (j+1)))) ≤
    f.v (-m) n - f.v (-m) (-n) + (f.v (m+1) n - f.v (m+1) (-n)) := by
  rw [sum_comm, ← f.lineY, ← f.lineY (m+1), ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [sum_add_distrib, f.lineX, f.lineX]
  have H (y : ℤ) (lo : -(n:ℤ) ≤ y) (up : y ≤ n+1) :
      2 * (f.u m y - f.u (-m) y) ≤ f.dy (-m) y + f.dy (m+1) y := by
    have b := (h (-m) y (by omega) (by omega) lo up).east
    have t := (h (m+1) y (by omega) (by omega) lo up).west
    rw [add_sub_cancel_right] at t
    linarith
  have := mem_range.mp hj
  linarith [H (-j) (by omega) (by omega), H (j+1) (by omega) (by omega)]

/-- The four corners pay at least four times the total interior flux.
The edges drop out by summing the local inequalities along each line. -/
theorem rectangle (m n : ℕ)
    (h : ∀ x y : ℤ, -(m:ℤ) ≤ x → x ≤ m+1 → -(n:ℤ) ≤ y → y ≤ n+1 → f.Valid x y) :
    16 + 4 * (∑ i ∈ range m, ∑ j ∈ range n, f.corners i j) ≤ f.corners m n := by
  have a := h (-m) (-n) (by omega) (by omega) (by omega) (by omega)
  have b := h (-m) (n+1) (by omega) (by omega) (by omega) (by omega)
  have c := h (m+1) (-n) (by omega) (by omega) (by omega) (by omega)
  have d := h (m+1) (n+1) (by omega) (by omega) (by omega) (by omega)
  have hs := add_le_add (f.sideX m n h) (f.sideY m n h)
  rw [← mul_add, ← sum_add_distrib] at hs
  simp_rw [← sum_add_distrib] at hs
  have he (i j : ℕ) : f.corners i j =
      ((f.dy (-i) (-j) + f.dy (-i) (j+1)) + (f.dy (i+1) (-j) + f.dy (i+1) (j+1))) +
      ((f.dx (-i) (-j) + f.dx (i+1) (-j)) + (f.dx (-i) (j+1) + f.dx (i+1) (j+1))) := by
    unfold corners total
    ring
  simp_rw [← he] at hs
  have bd := b.south
  have cw := c.west
  have ds := d.south
  have dw := d.west
  simp only [add_sub_cancel_right] at bd cw ds dw
  conv_rhs => unfold corners total
  linarith only [a.east,a.north,b.east,bd,cw,c.north,dw,ds,hs]

theorem corner_growth (m n : ℕ)
    (h : ∀ x y : ℤ, -(m:ℤ) ≤ x → x ≤ m+1 → -(n:ℤ) ≤ y → y ≤ n+1 → f.Valid x y) :
    16 * (D m n : ℝ) ≤ f.corners m n := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    apply le_trans _ (f.rectangle m n h)
    rw [D_sum]
    push_cast
    have main : (∑ i ∈ range m, ∑ j ∈ range n, 16 * (D i j : ℝ)) ≤
        ∑ i ∈ range m, ∑ j ∈ range n, f.corners i j := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have il := mem_range.mp hi
      have jl := mem_range.mp hj
      exact ih i il j fun x y h1 h2 h3 h4 => h x y (by omega) (by omega) (by omega) (by omega)
    simp_rw [← mul_sum] at main
    linarith

end Flow

/-- The head table plus *any* real-valued function of the entire board.
The paint term need not be a sum of single-site weights. -/
structure Clock where
  head : Point → Dir → ℝ
  paint : (Point → Bool) → ℝ

def Clock.value (C : Clock) (s : State) := C.head s.pos s.dir + C.paint s.board

def horizontal : Dir → Bool
  | .east | .west => true
  | .north | .south => false

def hor (phase : Bool) (p : Point) := decide ((p.1+p.2)%2 = 0) == phase

/-- Only transitions staying in the board need to increment the clock.
One may fix the checkerboard phase and use a completely different clock
for the other phase. -/
def Gains (N : ℕ) (phase : Bool) (C : Clock) : Prop :=
  ∀ s, StartsIn N N s → horizontal s.dir = hor phase s.pos →
    InBoard N N (step s).pos → 1 + C.value s ≤ C.value (step s)

private def cell (c x y : ℤ) : Point := (c+x,c+y)

private def edges (C : Clock) (phase : Bool) (c : ℤ) : Flow where
  u x y := if hor phase (cell c x y) then -C.head (cell c x y) .west
             else C.head (cell c (x+1) y) .east
  v x y := if hor phase (cell c x y) then C.head (cell c x (y+1)) .north
             else -C.head (cell c x y) .south

private theorem backX (C : Clock) (phase : Bool) (c x y : ℤ) :
    (edges C phase c).u (x-1) y =
      if hor phase (cell c x y) then C.head (cell c x y) .east
      else -C.head (cell c (x-1) y) .west := by
  have h : hor phase (cell c (x-1) y) = !hor phase (cell c x y) := by
    cases phase <;> simp [hor, cell, ← decide_not, decide_eq_decide] <;> omega
  simp only [edges, h, sub_add_cancel]
  cases hor phase (cell c x y) <;> rfl

private theorem backY (C : Clock) (phase : Bool) (c x y : ℤ) :
    (edges C phase c).v x (y-1) =
      if hor phase (cell c x y) then -C.head (cell c x (y-1)) .south
      else C.head (cell c x y) .north := by
  have h : hor phase (cell c x (y-1)) = !hor phase (cell c x y) := by
    cases phase <;> simp [hor, cell, ← decide_not, decide_eq_decide] <;> omega
  simp only [edges, h, sub_add_cancel]
  cases hor phase (cell c x y) <;> rfl

private def oneCell (p : Point) (b : Bool) : Point → Bool :=
  fun q => if q = p then b else false

private theorem local_gain {C : Clock} {N : ℕ} {phase : Bool} (h : Gains N phase C)
    {p : Point} (hp : InBoard N N p) (near : ∀ d, InBoard N N (p + vec d))
    (d : Dir) (hd : horizontal d = hor phase p) (b : Bool) :
    1 + (C.head p d + C.paint (oneCell p b)) ≤
      C.head (p + vec (turn b d)) (turn b d) + C.paint (oneCell p (!b)) := by
  let s : State := ⟨oneCell p b, p, d⟩
  have hs : StartsIn N N s := by
    refine ⟨hp, ?_⟩
    intro q hq
    by_cases hqp : q = p
    · exact hqp.symm ▸ hp
    · simp [s, oneCell, hqp] at hq
  have hstep : step s = ⟨oneCell p (!b),p + vec (turn b d),turn b d⟩ := by
    have he : (fun q => if q = p then !(oneCell p b q) else oneCell p b q) =
        oneCell p (!b) := by
      funext q
      by_cases hq : q = p <;> simp [oneCell,hq]
    simp only [step, s, he, show oneCell p b p = b by simp [oneCell]]
  have he := h s hs hd (by rw [hstep]; exact near _)
  rw [hstep] at he
  exact he

private theorem valid {C : Clock} {N : ℕ} {phase : Bool} (h : Gains N phase C)
    {c x y : ℤ} (hp : InBoard N N (cell c x y))
    (near : ∀ d, InBoard N N (cell c x y + vec d)) :
    (edges C phase c).Valid x y := by
  have he := local_gain h hp near
  have e : cell c x y + vec .east = cell c (x+1) y := by simp [cell,vec,add_assoc]
  have w : cell c x y + vec .west = cell c (x-1) y := by simp [cell,vec,sub_eq_add_neg,add_assoc]
  have n : cell c x y + vec .north = cell c x (y+1) := by simp [cell,vec,add_assoc]
  have s : cell c x y + vec .south = cell c x (y-1) := by simp [cell,vec,sub_eq_add_neg,add_assoc]
  cases hh : hor phase (cell c x y) with
  | true =>
    have a := he .east hh.symm true
    have b := he .east hh.symm false
    have u := he .west hh.symm true
    have v := he .west hh.symm false
    simp only [turn, left, right, Bool.false_eq_true, if_false, if_true,
      Bool.not_true, Bool.not_false, n, s] at a b u v
    constructor <;> simp only [Flow.dx, Flow.dy, backX, backY] <;> simp only [edges, hh, if_true] <;>
      linarith only [a,b,u,v]
  | false =>
    have a := he .north hh.symm true
    have b := he .north hh.symm false
    have u := he .south hh.symm true
    have v := he .south hh.symm false
    simp only [turn, left, right, Bool.false_eq_true, if_false, if_true,
      Bool.not_true, Bool.not_false, e, w] at a b u v
    constructor <;> simp only [Flow.dx, Flow.dy, backX, backY] <;> simp only [edges, hh, Bool.false_eq_true,
      if_false] <;> linarith only [a,b,u,v]

private theorem total_le {C : Clock} {N : ℕ} {phase : Bool} {a b : ℝ}
    (lo : ∀ p d, InBoard N N p → horizontal d = hor phase p → a ≤ C.head p d)
    (hi : ∀ p d, InBoard N N p → horizontal d = hor phase p → C.head p d ≤ b)
    {c x y : ℤ} (hp : InBoard N N (cell c x y))
    (near : ∀ d, InBoard N N (cell c x y + vec d)) :
    (edges C phase c).total x y ≤ 2*(b-a) := by
  have out (d : Dir) (hd : horizontal d ≠ hor phase (cell c x y)) :
      C.head (cell c x y + vec d) d ≤ b := by
    apply hi _ _ (near d)
    cases d <;> cases phase <;> simp [hor,cell,vec,horizontal,← decide_not] at hd ⊢ <;> omega
  have e : cell c x y + vec .east = cell c (x+1) y := by simp [cell,vec,add_assoc]
  have w : cell c x y + vec .west = cell c (x-1) y := by simp [cell,vec,sub_eq_add_neg,add_assoc]
  have n : cell c x y + vec .north = cell c x (y+1) := by simp [cell,vec,add_assoc]
  have s : cell c x y + vec .south = cell c x (y-1) := by simp [cell,vec,sub_eq_add_neg,add_assoc]
  simp only [Flow.total, Flow.dx, Flow.dy, backX, backY]
  cases hh : hor phase (cell c x y) with
  | true =>
    have u := out .north (by rw [hh]; decide)
    have v := out .south (by rw [hh]; decide)
    rw [n] at u
    rw [s] at v
    simp only [edges, hh, if_true]
    linarith only [u, v, lo _ .west hp hh.symm, lo _ .east hp hh.symm]
  | false =>
    have u := out .east (by rw [hh]; decide)
    have v := out .west (by rw [hh]; decide)
    rw [e] at u
    rw [w] at v
    simp only [edges, hh, Bool.false_eq_true, if_false]
    linarith only [u, v, lo _ .north hp hh.symm, lo _ .south hp hh.symm]

private theorem inside {N r : ℕ} (hr : 2*r+4 ≤ N) {x y : ℤ} (h₁ : -(r:ℤ) ≤ x)
    (h₂ : x ≤ r+1) (h₃ : -(r:ℤ) ≤ y) (h₄ : y ≤ r+1) :
    InBoard N N (cell (r+1) x y) ∧ ∀ d, InBoard N N (cell (r+1) x y + vec d) := by
  constructor
  · simp only [cell, InBoard]; omega
  · intro d; cases d <;> simp [cell, InBoard, vec] <;> omega

/-- The head table alone must span at least twice a diagonal Delannoy number.
The outer layer of the square is reserved for the last landing. -/
theorem head_range {C : Clock} {N r : ℕ} {phase : Bool} {a b : ℝ}
    (hr : 2*r+4 ≤ N) (h : Gains N phase C)
    (lo : ∀ p d, InBoard N N p → horizontal d = hor phase p → a ≤ C.head p d)
    (hi : ∀ p d, InBoard N N p → horizontal d = hor phase p → C.head p d ≤ b) :
    2 * (D r r : ℝ) ≤ b-a := by
  let f := edges C phase ((r:ℤ)+1)
  have val (x y : ℤ) (h₁ : -(r:ℤ) ≤ x) (h₂ : x ≤ r+1) (h₃ : -(r:ℤ) ≤ y)
      (h₄ : y ≤ r+1) : f.Valid x y ∧ f.total x y ≤ 2*(b-a) := by
    obtain ⟨hp, hn⟩ := inside hr h₁ h₂ h₃ h₄
    exact ⟨valid h hp hn, total_le lo hi hp hn⟩
  have large := f.corner_growth r r fun x y i j k l => (val x y i j k l).1
  unfold Flow.corners at large
  linarith only [large,
    (val (-r) (-r) (by omega) (by omega) (by omega) (by omega)).2,
    (val (-r) (r+1) (by omega) (by omega) (by omega) (by omega)).2,
    (val (r+1) (-r) (by omega) (by omega) (by omega) (by omega)).2,
    (val (r+1) (r+1) (by omega) (by omega) (by omega) (by omega)).2]

/-- A uniform interval on all initial positions, headings in the fixed
phase and boards supported inside the square. -/
def Covers (N : ℕ) (phase : Bool) (C : Clock) (a b : ℝ) : Prop :=
  ∀ s, StartsIn N N s → horizontal s.dir = hor phase s.pos →
    a ≤ C.value s ∧ C.value s ≤ b

theorem range_lower {C : Clock} {N r : ℕ} {phase : Bool} {a b : ℝ}
    (hr : 2*r+4 ≤ N) (h : Gains N phase C) (hc : Covers N phase C a b) :
    2 * (D r r : ℝ) ≤ b-a := by
  let B : Point → Bool := fun _ => false
  have at_blank (p d) (hp : InBoard N N p) (hd : horizontal d = hor phase p) :
      a - C.paint B ≤ C.head p d ∧ C.head p d ≤ b - C.paint B := by
    have hv := hc ⟨B,p,d⟩ ⟨hp,by simp [B]⟩ hd
    simp only [Clock.value] at hv
    constructor <;> linarith
  have hl := head_range hr h (fun p d hp hd => (at_blank p d hp hd).1)
    (fun p d hp hd => (at_blank p d hp hd).2)
  linarith

/-- A matching order obstruction, with an explicit absolute constant.
If a clock gains one per update, its range is at least 3^(N-5)/√N. -/
theorem range_squared {C : Clock} {N : ℕ} {phase : Bool} {a b : ℝ}
    (hN : 4 ≤ N) (h : Gains N phase C) (hc : Covers N phase C a b) :
    (9:ℝ)^N ≤ 9^5 * N * (b-a)^2 := by
  let r := (N-4)/2
  have hr : 2*r+4 ≤ N := by unfold r; omega
  have h₀ : 0 < (D r r : ℝ) := by exact_mod_cast D_pos r r
  have h₁ : (81:ℝ)^r ≤ 7 * ((r:ℝ)+1) * (D r r : ℝ)^2 := by exact_mod_cast D_sq_lower r
  have h₂ : 7 * ((r:ℝ)+1) ≤ 4 * N := by exact_mod_cast (show 7*(r+1) ≤ 4*N by omega)
  have h₃ := range_lower hr h hc
  calc
    (9:ℝ)^N ≤ 9^(5+2*r) := pow_le_pow_right₀ (by norm_num) (by unfold r; omega)
    _ = 9^5 * 81^r := by rw [pow_add, pow_mul]; norm_num
    _ ≤ 9^5 * (7 * ((r:ℝ)+1) * (D r r : ℝ)^2) := by gcongr
    _ ≤ 9^5 * (4 * N * (D r r : ℝ)^2) := by gcongr
    _ = 9^5 * N * (2 * (D r r : ℝ))^2 := by ring
    _ ≤ 9^5 * N * (b-a)^2 := by gcongr

open Filter
open scoped Topology

/-- Even allowing a completely different choice for each N and phase,
no polynomial range can pay for every inside step by this method. -/
theorem no_polynomial_range (K : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (phase : Bool) (C : Clock) (a b : ℝ),
      Gains N phase C → Covers N phase C a b → K * (N:ℝ)^k < b-a := by
  have lim : Tendsto (fun N : ℕ => (9:ℝ)^5 * K^2 * ((N:ℝ)^(k*2+1) / 9^N))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt (k*2+1)
      (show 1 < (9:ℝ) by norm_num)).const_mul ((9:ℝ)^5 * K^2)
  filter_upwards [eventually_ge_atTop 4, lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with N hN hsmall
  intro phase C a b h hc
  have hpos : 0 < b-a := lt_of_lt_of_le
    (mul_pos (by norm_num : (0:ℝ)<2) (show (0:ℝ) < D 0 0 by norm_num))
    (range_lower (r:=0) (by omega) h hc)
  have hs : 9^5 * (N:ℝ) * (K * (N:ℝ)^k)^2 < 9^N := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < 9^N)] at hsmall
    rw [pow_succ (N:ℝ) (k*2), pow_mul] at hsmall
    linarith only [hsmall]
  apply lt_of_not_ge
  intro hle
  exact (not_le_of_gt hs) ((range_squared hN h hc).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hle 2) (by positivity)))

end Langton.ClockBarrier
