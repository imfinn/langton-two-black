import Langton.Core

/-!
# A limit on local transfer bounds for two neighboring columns

Each visit below is a genuine finite run of the ant inside a 2×6 rectangle.
Between visits an unspecified exterior supplies a new entry row on the side
just reached. Both columns retain their exact paint. The exterior is *not*
checked for joint realizability. Thus these are counterexamples to a
local certificate scheme, not long trajectories in a finite square.

Consider an additive value on a seam tape that prices each ordered pair
of consecutive crossing rows. A scheme transferring this value to the next
seam two columns farther right must accommodate a small directed cycle.
In a stack of k such transfers, even prices allowed to vary with depth and
height have to grow exponentially. We use the two checkerboard alignments
of one 24-visit cycle. Both tapes change row by one at every crossing.
-/

namespace Langton.PairAmplifier

/-- Bit 6x+y represents a black square. Outside the window use white. -/
def paint (m : ℕ) (z : Point) : Bool :=
  decide (0 ≤ z.1 ∧ z.1 < 2 ∧ 0 ≤ z.2 ∧ z.2 < 6) &&
    m.testBit (6 * z.1.toNat + z.2.toNat)

structure Visit where
  mask : ℕ
  fromLeft : Bool
  entry : ℕ
  time : ℕ
  exitRow : ℕ

def Visit.start (c : Visit) : State :=
  ⟨paint c.mask, (if c.fromLeft then 0 else 1, c.entry), if c.fromLeft then .east else .west⟩

/-- Check every read, the first exit position and heading, and the entire
paint seen by the next visit, including when the schedule wraps around. -/
def follows (p : ℕ) (c d : Visit) : Bool :=
  let z := run c.start c.time
  decide (c.mask < 4096 ∧ 0 < c.time ∧ c.entry < 6 ∧ c.exitRow < 6 ∧
    (c.entry + (if c.fromLeft then 0 else 1)) % 2 = p) &&
  (List.range c.time).all (fun n =>
    let a := (run c.start n).pos
    decide (0 ≤ a.1 ∧ a.1 < 2 ∧ 0 ≤ a.2 ∧ a.2 < 6)) &&
  decide (z.pos = (if d.fromLeft then -1 else 2, (c.exitRow : ℤ)) ∧
    z.dir = (if d.fromLeft then .west else .east)) &&
  (List.range 12).all (fun n =>
    let a : Point := (↑(n/6 : ℕ), ↑(n%6 : ℕ))
    z.board a == paint d.mask a)

def adjacent {α : Type} (w : List α) := w.zip (w.rotate 1)

/-- Rows in chronological order on the specified side, including both
entrances and exits. The next entrance determines the previous exit side. -/
def tape (l : Bool) (w : List Visit) :=
  (adjacent w).flatMap fun (c,d) =>
    (if c.fromLeft = l then [c.entry] else []) ++
    (if d.fromLeft = l then [c.exitRow] else [])

def unitGaps (w : List ℕ) : Bool :=
  (adjacent w).all fun (a,b) => decide (a+1 = b ∨ b+1 = a)

/-- These tests impose even the additional restriction of unit gaps
between *all* consecutive crossings on either seam. -/
def legal (p : ℕ) (w : List Visit) : Bool :=
  (adjacent w).all (fun (c,d) => follows p c d) &&
    unitGaps (tape true w) && unitGaps (tape false w)

def circuit : List Visit := [
  ⟨3903, true, 0, 2, 1⟩, ⟨3900, true, 2, 2, 3⟩, ⟨3888, true, 2, 2, 1⟩,
  ⟨3894, true, 2, 8, 2⟩, ⟨2594, false, 3, 6, 2⟩, ⟨2606, false, 3, 12, 3⟩,
  ⟨2151, true, 2, 6, 3⟩, ⟨2919, true, 2, 4, 4⟩, ⟨3435, false, 5, 2, 4⟩,
  ⟨363, false, 3, 2, 4⟩, ⟨1899, false, 3, 2, 2⟩, ⟨1131, false, 1, 2, 2⟩,
  ⟨1515, false, 1, 2, 0⟩, ⟨1323, false, 1, 4, 3⟩, ⟨1191, true, 4, 2, 3⟩,
  ⟨1215, true, 2, 2, 3⟩, ⟨1203, true, 4, 2, 5⟩, ⟨1155, true, 4, 2, 3⟩,
  ⟨1179, true, 2, 4, 2⟩, ⟨1309, false, 3, 6, 4⟩, ⟨1285, false, 3, 8, 3⟩,
  ⟨3885, true, 2, 2, 3⟩, ⟨3873, true, 4, 2, 3⟩, ⟨3897, true, 2, 2, 1⟩]

/-- Reverse the six rows and complement the colors to exchange phases.
This second schedule is checked directly too. -/
def mirror : List Visit :=
  circuit.map fun c => ⟨(List.range 12).foldl (fun m n =>
    if c.mask.testBit (6 * (n/6) + 5 - n%6) then m else m + 2^n) 0,
    c.fromLeft, 5-c.entry, c.time, 5-c.exitRow⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem circuit_legal : legal 0 circuit = true := by decide +kernel
theorem mirror_legal : legal 1 mirror = true := by decide +kernel

theorem circuit_rows :
    tape true circuit = [0,1,2,3,2,1,2,3,2,3,2,3,4,3,2,3,4,5,4,3,2,3,2,3,4,3,2,1] ∧
    tape false circuit = [2,3,2,3,4,5,4,3,4,3,2,1,2,1,0,1,2,3,4,3] := by decide +kernel

theorem mirror_rows :
    tape true mirror = [5,4,3,2,3,4,3,2,3,2,3,2,1,2,3,2,1,0,1,2,3,2,3,2,1,2,3,4] ∧
    tape false mirror = [3,2,3,2,1,0,1,2,1,2,3,4,3,4,5,4,3,2,1,2] := by decide +kernel

abbrev Price := ℕ → ℕ → ℝ
abbrev Row := ℕ → ℝ

/-- The two possible orders of a unit gap may have different prices. -/
def edge (c : Price) (j : ℕ) := c j (j+1) + c (j+1) j

def charge (c : Price) (j : ℕ) (w : List ℕ) :=
  ((adjacent w).map fun (a,b) => c (j+a) (j+b)).sum

/-- Necessary test for transferring the left score to the right for
every locally allowed cyclic drive. Test k successive blocks and all
offsets of these small windows in 4k+2 rows. The leftmost column of
each block has its horizontal arrivals on even absolute rows. -/
def Transfer (k : ℕ) (P : ℕ → Price) : Prop :=
  ∀ i < k, ∀ j, j+4 ≤ 4*k → ∀ w, legal (j%2) w = true →
    charge (P i) j (tape true w) ≤ charge (P (i+1)) j (tape false w)

/-- Right tape multiplicities in the two alignments. -/
def R (f : Row) (j : ℕ) : ℝ :=
  if j%2 = 0 then
    f j + 2*f (j+1) + 3*f (j+2) + 3*f (j+3) + f (j+4)
  else
    f j + 3*f (j+1) + 3*f (j+2) + 2*f (j+3) + f (j+4)

/-- The left tape contains four additional occurrences in each
direction across the central pair of rows. -/
def L (f : Row) (j : ℕ) : ℝ := R f j + 4*f (j+2)

private theorem charges (c : Price) (j : ℕ) (w : List Visit)
    (hw : (j%2 = 0 ∧ w = circuit) ∨ (j%2 = 1 ∧ w = mirror)) :
    charge c j (tape true w) = L (edge c) j ∧
    charge c j (tape false w) = R (edge c) j := by
  rcases hw with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [circuit_rows.1,circuit_rows.2]
    constructor <;> norm_num [charge, adjacent, List.rotate, L, R, h, edge, Nat.add_assoc] <;> ring
  · rw [mirror_rows.1,mirror_rows.2]
    constructor <;> norm_num [charge, adjacent, List.rotate, L, R, h, edge, Nat.add_assoc] <;> ring

theorem one_block {k : ℕ} {P : ℕ → Price} (h : Transfer k P)
    {i j : ℕ} (hi : i < k) (hj : j+4 ≤ 4*k) :
    L (edge (P i)) j ≤ R (edge (P (i+1))) j := by
  have hit : ∃ w, legal (j%2) w = true ∧
      ((j%2 = 0 ∧ w = circuit) ∨ (j%2 = 1 ∧ w = mirror)) := by
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with he|ho
    · exact ⟨circuit,he.symm ▸ circuit_legal, .inl ⟨he,rfl⟩⟩
    · exact ⟨mirror,ho.symm ▸ mirror_legal, .inr ⟨ho,rfl⟩⟩
  obtain ⟨w,hw,hc⟩ := hit
  rw [← (charges (P i) j w hc).1, ← (charges (P (i+1)) j w hc).2]
  exact h i hi j hj w hw

/-- In particular, a depth-independent price cannot be positive on
every unit gap. The first window already forces a nonpositive one. -/
theorem stationary {c : Price} (h : Transfer 1 (fun _ => c)) :
    edge c 2 ≤ 0 := by
  have ht := one_block h (i:=0) (j:=0) (by decide) (by decide)
  change R (edge c) 0 + 4 * edge c 2 ≤ R (edge c) 0 at ht
  linarith

/-! We can allow completely different prices at each depth. The two
positive linear operators commute because the extra term is a shift
by two and the coefficients have period two. Each iteration uses four
extra rows. -/

private theorem commute : Function.Commute L R := by
  intro f
  funext j
  have hj : (j+2)%2 = j%2 := by omega
  unfold L
  simp only [R, hj, Nat.add_assoc]
  split <;> ring

private def MonoFour (F : Row → Row) : Prop :=
  ∀ {f g : Row} {j : ℕ}, (∀ u ≤ j+4, f u ≤ g u) → F f j ≤ F g j

private theorem R_mono : MonoFour R := by
  intro f g j h
  have h₀ := h j (by omega)
  have h₁ := h (j+1) (by omega)
  have h₂ := h (j+2) (by omega)
  have h₃ := h (j+3) (by omega)
  have h₄ := h (j+4) (by omega)
  unfold R
  split <;> linarith

private theorem L_mono : MonoFour L := by
  intro f g j h
  exact add_le_add (R_mono h) (mul_le_mul_of_nonneg_left (h (j+2) (by omega)) (by norm_num))

private theorem iter_mono {F : Row → Row} (hF : MonoFour F) (i : ℕ)
    {f g : Row} {j : ℕ} (h : ∀ u ≤ j+4*i, f u ≤ g u) :
    F^[i] f j ≤ F^[i] g j := by
  induction i generalizing j with
  | zero => exact h j (by omega)
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact hF fun v hv => ih fun u hu => h u (by omega)

private theorem compare {k : ℕ} {P : ℕ → Price} (h : Transfer k P)
    (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j+4*i ≤ 4*k) :
    L^[i] (edge (P 0)) j ≤ R^[i] (edge (P i)) j := by
  induction i generalizing j with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply R]
    calc
      _ ≤ L (R^[i] (edge (P i))) j :=
        L_mono fun u hu => ih (by omega) u (by omega)
      _ = R^[i] (L (edge (P i))) j := by rw [commute.iterate_right i _]
      _ ≤ _ := iter_mono R_mono i fun u hu => one_block h (by omega) (by omega)

private theorem L_const (i : ℕ) : L^[i] (fun _ => 1) = fun _ => (14:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    unfold L R
    split <;> ring

private theorem R_const (i : ℕ) (M : ℝ) :
    R^[i] (fun _ => M) = fun _ => (10:ℝ)^i*M := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    unfold R
    split <;> ring

/-- The test uses 2k columns and 4k+2 rows. The terminal prices have
exponential range relative to any common positive initial floor.
No positivity hypothesis is needed at the intermediate seams. -/
theorem price_growth {k : ℕ} {P : ℕ → Price} {M : ℝ} (h : Transfer k P)
    (floor : ∀ j ≤ 4*k, 1 ≤ edge (P 0) j)
    (cap : ∀ j ≤ 4*k, edge (P k) j ≤ M) :
    (7/5 : ℝ)^k ≤ M := by
  have lower := iter_mono L_mono k (f:=fun _ => 1) (g:=edge (P 0)) (j:=0)
    (fun u hu => floor u (by omega))
  have upper := iter_mono R_mono k (f:=edge (P k)) (g:=fun _ => M) (j:=0)
    (fun u hu => cap u (by omega))
  rw [L_const] at lower
  rw [R_const] at upper
  rw [show (7/5:ℝ) = 14/10 by norm_num, div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact lower.trans ((compare h k le_rfl 0 (by omega)).trans upper)

open Filter
open scoped Topology

/-- The price table may even be chosen afresh for every size. -/
theorem no_polynomial_cap (C : ℝ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ P, Transfer k P →
      (∀ j ≤ 4*k, 1 ≤ edge (P 0) j) →
      ∃ j ≤ 4*k, C*(k:ℝ)^d < edge (P k) j := by
  have lim : Tendsto (fun k : ℕ => C * ((k:ℝ)^d / (7/5:ℝ)^k)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d
      (show 1 < (7/5:ℝ) by norm_num)).const_mul C
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k hsmall
  intro P h floor
  by_contra! hcap
  have bad := price_growth h floor hcap
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < (7/5:ℝ)^k), one_mul] at hsmall
  exact (not_le_of_gt hsmall) bad

/-! For depth-independent prices, even remembering the last *two*
crossings fails. This second cycle has the same triple histogram on
both seams apart from repeated alternation on the central two rows. -/

def tripleCircuit : List Visit := [
  ⟨2, true, 2, 8, 2⟩, ⟨327, false, 3, 2, 4⟩, ⟨1863, false, 3, 2, 2⟩,
  ⟨1095, false, 1, 2, 2⟩, ⟨1479, false, 3, 8, 3⟩, ⟨4079, true, 4, 6, 3⟩,
  ⟨2543, true, 2, 2, 3⟩, ⟨2531, true, 2, 6, 1⟩, ⟨2147, true, 0, 2, 1⟩,
  ⟨2144, true, 2, 2, 1⟩, ⟨2150, true, 2, 6, 3⟩, ⟨2918, true, 2, 4, 4⟩,
  ⟨3434, false, 5, 2, 4⟩, ⟨362, false, 3, 2, 4⟩, ⟨1898, false, 3, 2, 2⟩,
  ⟨1130, false, 1, 2, 2⟩, ⟨1514, false, 1, 2, 0⟩, ⟨1322, false, 1, 4, 3⟩,
  ⟨1190, true, 2, 6, 3⟩, ⟨1958, true, 4, 2, 3⟩, ⟨1982, true, 4, 2, 5⟩,
  ⟨1934, true, 4, 6, 3⟩, ⟨398, true, 2, 2, 3⟩, ⟨386, true, 2, 6, 1⟩]

theorem triple_legal : legal 0 tripleCircuit = true := by decide +kernel

theorem triple_rows :
    tape true tripleCircuit = [2,3,4,3,2,3,2,1,0,1,2,1,2,3,2,3,2,3,4,3,4,5,4,3,2,3,2,1] ∧
    tape false tripleCircuit = [2,3,4,3,2,1,2,3,4,5,4,3,4,3,2,1,2,1,0,1] := by decide +kernel

def charge3 (c : ℕ → ℕ → ℕ → ℝ) (w : List ℕ) : ℝ :=
  (((adjacent w).zip (w.rotate 2)).map fun ((x,y),z) => c x y z).sum

/-- The whole difference consists of four extra unit bounces of each
orientation on the central pair of rows. No other triple has a net effect. -/
theorem triple_excess (c : ℕ → ℕ → ℕ → ℝ) :
    charge3 c (tape true tripleCircuit) - charge3 c (tape false tripleCircuit) =
      4 * (c 2 3 2 + c 3 2 3) := by
  rw [triple_rows.1,triple_rows.2]
  norm_num [charge3, adjacent, List.rotate]
  ring

/-- A common score pricing the last three crossings at every event
cannot give a positive combined value to the two alternating triples. -/
theorem stationary_triples (c : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ w, legal 0 w = true → charge3 c (tape true w) ≤ charge3 c (tape false w)) :
    c 2 3 2 + c 3 2 3 ≤ 0 := by
  linarith only [h tripleCircuit triple_legal, triple_excess c]

end Langton.PairAmplifier
