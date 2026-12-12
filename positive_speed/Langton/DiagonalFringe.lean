import Langton.DiagonalVisits
import Langton.DiagonalClock
import Langton.DiagonalCertificate

/-!
# Visits near the four corners

The earlier finite-history estimate controls a weighted sum over a run.
Normalize its exponential weight to be one at a chosen corner. The whole
square has normalized mass at most (57/25)², irrespective of side length.
A visit within distance d of that corner contributes at least (32/57)^d.
The result charges the whole triangular region together.
-/

namespace Langton.DiagonalVisits
open Diagonal Finset

private noncomputable def r : ℝ := 57/32
private theorem r_ge : 1 ≤ r := by norm_num [r]
private theorem r_pos : 0 < r := by norm_num [r]
private def edge (N : ℕ) (a : ℤ) := if a = 1 then (N:ℤ)-1 else 0
private noncomputable def axis (N : ℕ) (a x : ℤ) : ℝ := r ^ (a*x - edge N a)
private noncomputable def mass (N : ℕ) (a c : ℤ) (p : Point) : ℝ :=
  r ^ (k a c p - edge N a - edge N c)

variable {N n t : ℕ} {s : State} {a b c : ℤ}

private theorem axis_bound (ha : a = 1 ∨ a = -1) (N : ℕ) :
    ∑ x ∈ Ico (0:ℤ) N, axis N a x ≤ 57/25 := by
  have eq : (∑ x ∈ Ico (0:ℤ) N, axis N a x) = ∑ j ∈ range N, ((32:ℝ)/57)^j := by
    symm
    refine sum_bij (fun j _ => if a = 1 then (N:ℤ)-1-j else (j:ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      rw [mem_Ico]
      dsimp only
      split <;> omega
    · intro i _ j _ h
      dsimp only at h
      split at h <;> omega
    · intro x hx
      rw [mem_Ico] at hx
      by_cases h : a = 1
      · exact ⟨(N-1-x).toNat,mem_range.mpr (by omega),by dsimp only; rw [if_pos h]; omega⟩
      · exact ⟨x.toNat,mem_range.mpr (by omega),by dsimp only; rw [if_neg h]; omega⟩
    · intro j _
      unfold axis
      have eq : a*(if a = 1 then (N:ℤ)-1-j else (j:ℤ)) - edge N a = -(j:ℤ) := by
        rcases ha with rfl|rfl <;> norm_num [edge]
      rw [eq,zpow_neg,zpow_natCast,← inv_pow,r,inv_div]
  rw [eq]
  linarith only [geom_sum_mul ((32:ℝ)/57) N,
    (show 0 ≤ ((32:ℝ)/57)^N by positivity)]

private theorem board_mass (hs : Sign a c) (N : ℕ) :
    ∑ p ∈ cells N, mass N a c p ≤ (57/25)^2 := by
  have eq (p : Point) : mass N a c p = axis N a p.1 * axis N c p.2 := by
    unfold mass k axis
    rw [← zpow_add₀ r_pos.ne']
    congr 1
    ring
  simp only [cells,sum_product,eq]
  rw [← sum_mul_sum,sq]
  exact mul_le_mul (axis_bound hs.1 _) (axis_bound hs.2 _)
    (sum_nonneg fun _ _ => (zpow_pos r_pos _).le) (by norm_num)

private theorem mass_le_one (hs : Sign a c) {p : Point} (hp : InBoard N N p) :
    mass N a c p ≤ 1 := by
  apply zpow_le_one_of_nonpos₀ r_ge
  unfold InBoard at hp
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num [k,edge] <;> omega

/-- Normalize the clock before estimating the two head costs. -/
private theorem run_mass (hs : Sign a c) (stay : ∀ i ≤ n, InBoard N N (run s i).pos) :
    ∑ i ∈ range n, mass N a c (run s i).pos ≤ 400077 := by
  let L := r ^ (-edge N a - edge N c)
  have hL : 0 < L := zpow_pos r_pos _
  have rate : signTable.rate = r := by norm_num [Table.rate,signTable,r]
  have eq (p : Point) : L * weight signTable.rate a c p = mass N a c p := by
    unfold L weight mass
    rw [rate,← zpow_add₀ r_pos.ne']
    congr 1
    ring
  obtain ⟨j,hj⟩ := Table.begin_run signTable_valid a c (run s n)
  obtain ⟨i,hi,estimate⟩ := Table.telescope signTable_valid hs s n hj
  have scaled := mul_le_mul_of_nonneg_left estimate hL.le
  rw [mul_add,mul_left_comm L (signTable.amp:ℝ),mul_sub] at scaled
  simp only [mul_sum,← mul_assoc L,eq] at scaled
  have single (p : Point) (hp : InBoard N N p) (l : ℕ) (hl : l < signTable.size) :
      |mass N a c p * (signTable.get l).cost| ≤ (signTable.bound:ℝ) := by
    rw [abs_mul,abs_of_pos (show 0 < mass N a c p from zpow_pos r_pos _),mul_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mass_le_one hs hp)).trans
      (Table.cost_bound signTable_valid hl)
  have start := (abs_le.mp (single _ (stay 0 (by omega)) i hi.1)).1
  rw [run] at start
  have finish := (abs_le.mp (single _ (stay n le_rfl) j hj.1)).2
  have ht := tilt_bound hs (mass N a c) (cells N) s n fun t h =>
    mem_cells.mpr (stay t h.le)
  have pos (p : Point) : 0 < mass N a c p := zpow_pos r_pos _
  simp_rw [abs_of_pos (pos _)] at ht
  have paint := (abs_le.mp (ht.trans (board_mass hs N))).1
  have bo : (signTable.bound:ℝ) = 109542 := by norm_num [signTable]
  have am : (signTable.amp:ℝ) = 34817 := by norm_num [signTable]
  rw [am,← mul_sum] at scaled
  rw [bo] at start finish
  linarith only [scaled,start,finish,paint]

/-- With signs (a,c) choosing a corner, count all visits to the region
within Manhattan distance d of that corner. Setting n to t-1 omits the final move. -/
def cornerVisits (N : ℕ) (a c : ℤ) (s : State) (n d : ℕ) : ℕ :=
  ∑ i ∈ range n, if edge N a + edge N c - k a c (run s i).pos ≤ (d:ℤ) then 1 else 0

theorem corner_bound (hs : Sign a c) (ht : FirstExit N N s t) (d : ℕ) :
    (cornerVisits N a c s (t-1) d : ℝ) ≤ 400077 * (57/32:ℝ)^d := by
  by_cases pos : 0 < t
  · have stay (i : ℕ) (hi : i ≤ t-1) : InBoard N N (run s i).pos := by
      by_contra out
      have := ht.2 out
      omega
    calc
      _ ≤ (∑ i ∈ range (t-1), mass N a c (run s i).pos) * r^d := by
        rw [cornerVisits,Nat.cast_sum,sum_mul]
        apply sum_le_sum
        intro i _
        split
        next h =>
          rw [Nat.cast_one,mass,← zpow_natCast r d,← zpow_add₀ r_pos.ne']
          apply one_le_zpow₀ r_ge
          omega
        next =>
          rw [Nat.cast_zero]
          exact mul_nonneg (zpow_pos r_pos _).le (pow_pos r_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (run_mass hs stay) (pow_pos r_pos _).le
  · rw [show t-1 = 0 by omega]
    simp only [cornerVisits,range_zero,sum_empty,Nat.cast_zero]
    positivity

/-- Distance of a diagonal to the nearer end of its range. -/
def depth (N : ℕ) (j : ℤ) : ℕ := N-1-j.natAbs

private theorem included (hb : Sign 1 b) (N : ℕ) (j : ℤ) :
    ∃ a c, Sign a c ∧ ∀ p : Point, Reversal.z N b p = j →
      edge N a + edge N c - k a c p ≤ (depth N j:ℤ) := by
  by_cases hj : 0 ≤ j
  · refine ⟨1,b,hb,?_⟩
    intro p hp
    rcases hb.2 with rfl|rfl <;>
      norm_num [Reversal.z,edge,depth,k] at hp ⊢ <;> omega
  · refine ⟨-1,-b,⟨.inr rfl,by rcases hb.2 with rfl|rfl <;> norm_num⟩,?_⟩
    intro p hp
    rcases hb.2 with rfl|rfl <;>
      norm_num [Reversal.z,edge,depth,k] at hp ⊢ <;> omega

/-- For fixed depth this estimate is independent of the side length. -/
theorem visits_depth (hb : Sign 1 b) (ht : FirstExit N N s t) (j : ℤ) :
    (visits N b s (t-1) j : ℝ) ≤ 400077 * (57/32:ℝ)^(depth N j) := by
  obtain ⟨a,c,hs,h⟩ := included hb N j
  apply le_trans _ (corner_bound hs ht (depth N j))
  rw [Nat.cast_le]
  unfold visits cornerVisits
  apply sum_le_sum
  intro i _
  by_cases he : Reversal.z N b (run s i).pos = j
  · rw [if_pos he,if_pos (h _ he)]
  · rw [if_neg he]
    exact Nat.zero_le _

private theorem log_bound {d : ℕ} (hn : 0 < N) (hd : 5*d ≤ 12*Nat.log 2 N) :
    (57/32:ℝ)^d ≤ (N:ℝ)^2 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  have hlog : (2:ℝ)^Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  calc
    _ = (57/32:ℝ)^(5*d) := by rw [mul_comm,pow_mul]
    _ ≤ (57/32:ℝ)^(12*Nat.log 2 N) :=
      pow_le_pow_right₀ (by norm_num) hd
    _ = ((57/32:ℝ)^6)^(2*Nat.log 2 N) := by rw [← pow_mul,← mul_assoc]; rfl
    _ ≤ ((2:ℝ)^5)^(2*Nat.log 2 N) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = ((2:ℝ)^Nat.log 2 N)^(2*5) := by
      rw [← pow_mul,← pow_mul]
      ring_nf
    _ ≤ (N:ℝ)^(2*5) := pow_le_pow_left₀ (by positivity) hlog _
    _ = _ := by rw [pow_mul]

/-- The whole corner, through depth floor(12 floor(log₂ N) / 5), costs O(N²)
visits. The condition uses only integer arithmetic. -/
theorem corner_quadratic (hs : Sign a c) (ht : FirstExit N N s t)
    (hn : 0 < N) {d : ℕ} (hd : 5*d ≤ 12*Nat.log 2 N) :
    cornerVisits N a c s (t-1) d ≤ 400077*N^2 := by
  have h := (corner_bound hs ht d).trans (mul_le_mul_of_nonneg_left
    (log_bound hn hd) (by norm_num))
  exact_mod_cast h

theorem visits_fringe (hb : Sign 1 b) (ht : FirstExit N N s t)
    (hn : 0 < N) {j : ℤ} (hj : 5*depth N j ≤ 12*Nat.log 2 N) :
    visits N b s (t-1) j ≤ 400077*N^2 := by
  have h := (visits_depth hb ht j).trans (mul_le_mul_of_nonneg_left
    (log_bound hn hj) (by norm_num))
  exact_mod_cast h

/-- This remaining interior bound is open. -/
def InteriorPeak (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    ∃ b, Sign 1 b ∧ ∀ j, 12*Nat.log 2 N < 5*depth N j → visits N b s (t-1) j ≤ C*N^2

theorem peak_of_interior {C : ℕ} (h : InteriorPeak C) : Peak (max C 400077) := by
  intro N s t hs ht
  obtain ⟨b,hb,hi⟩ := h N s t hs ht
  have hn : 0 < N := by
    have := hs.1
    unfold InBoard at this
    omega
  refine ⟨b,hb,?_⟩
  intro j
  rcases le_or_gt (5*depth N j) (12*Nat.log 2 N) with hj|hj
  · exact (visits_fringe hb ht hn hj).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · exact (hi j hj).trans (Nat.mul_le_mul_right _ (le_max_left _ _))

theorem peak_iff_interior : (∃ C, Peak C) ↔ ∃ C, InteriorPeak C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro N s t hs ht
    obtain ⟨b,hb,hi⟩ := h N s t hs ht
    exact ⟨b,hb,fun j _ => hi j⟩
  · rintro ⟨C,h⟩
    exact ⟨_,peak_of_interior h⟩

theorem cubic_of_interior {C : ℕ} (h : InteriorPeak C) (N : ℕ) :
    unrestrictedSquareExit N ≤ 1 + 2*(max C 400077)*N^3 :=
  cubic_of_peak (peak_of_interior h) N

end Langton.DiagonalVisits
