import Langton.TwinThreshold

/-!
# Counting visits on one diagonal

For a fixed projection, EVERY admissible reversal grouping controls the
number of visits to EACH diagonal. Thus a quadratic bound on the largest
diagonal count is a sufficient intermediate target for cubic exit time.
The universal quadratic estimate itself is left as a hypothesis.

-/
namespace Langton.DiagonalVisits
open Finset Diagonal Reversal

def visits (N : ℕ) (b : ℤ) (s : State) (n : ℕ) (j : ℤ) : ℕ :=
  ∑ i ∈ range n, if z N b (run s i).pos = j then 1 else 0

variable {N n t : ℕ} {b : ℤ} {s : State} {g : ℕ → ℤ}

private def side (c q : ℤ) : ℤ := if c < q then 1 else -1

-- +1 exactly when moving away from the level. A landing on it has value -1.
private def head (j q u : ℤ) : ℤ :=
  if q = j then -1 else side j q * u

private theorem unit (hb : Sign 1 b) (s : State) : v b s = 1 ∨ v b s = -1 := by
  rw [v,k_vec hb]; split <;> simp

private theorem head_range (hb : Sign 1 b) (N : ℕ) (j : ℤ) (s : State) :
    |head j (z N b s.pos) (v b s)| ≤ 1 := by
  rcases unit hb s with h|h <;> simp only [head,side,h] <;> split_ifs <;> norm_num

set_option maxHeartbeats 1500000 in
private theorem local_step (j q u w a : ℤ) (hu : u = 1 ∨ u = -1)
    (hw : w = 1 ∨ w = -1) (ha : |2*q-a| ≤ 1) :
    (if q = j then 2 - |u-w| else 0) ≤
      head j (q+w) w - head j q u + side (2*j) a * (u-w) := by
  rw [abs_le] at ha
  rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;>
    simp only [head,side] <;> split_ifs <;> norm_num <;> omega

private theorem grouped_sign (b j : ℤ) (s : State) (n : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ range n, side (2*j) (g i) * drop b (run s i)) ≤ residual b s n g := by
  have into : ∀ i ∈ range n, g i ∈ (range n).image g :=
    fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to into (fun i => side (2*j) (g i) * drop b (run s i)),Reversal.residual]
  apply sum_le_sum
  intro c hc
  calc
    _ = side (2*j) c * ∑ i ∈ (range n).filter (fun i => g i = c), drop b (run s i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by unfold side; split <;> simp [le_abs_self,neg_le_abs]

def straightTwice (N : ℕ) (b : ℤ) (s : State) (n : ℕ) (j : ℤ) : ℤ :=
  ∑ i ∈ range n, if z N b (run s i).pos = j then 2 - |drop b (run s i)| else 0

theorem straight_bound (hb : Sign 1 b) (hg : Adjacent N b s n g) (j : ℤ) :
    straightTwice N b s n j ≤ residual b s n g + 2 := by
  let f (i : ℕ) := head j (z N b (run s i).pos) (v b (run s i))
  have h : straightTwice N b s n j ≤
      ∑ i ∈ range n, (f (i+1) - f i + side (2*j) (g i) * drop b (run s i)) := by
    apply sum_le_sum
    intro i hi
    have move : z N b (step (run s i)).pos = z N b (run s i).pos + v b (step (run s i)) := by
      simp only [z,step,k,v,Prod.fst_add,Prod.snd_add]
      ring
    simp only [f,run,move,drop]
    exact local_step _ _ _ _ _ (unit hb _) (unit hb _) (hg i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub] at h
  have h₀ : |f 0| ≤ 1 := head_range hb _ _ _
  have hn : |f n| ≤ 1 := head_range hb _ _ _
  linarith only [h,(abs_le.mp h₀).1,(abs_le.mp hn).2,grouped_sign b j s n g]

private theorem tilt_eq (hb : Sign 1 b) (s : State) :
    ((2 - |drop b s| : ℤ) : ℝ) = 1 + tilt 1 b s := by
  simp only [drop,v,k_vec hb,tilt]
  cases up 1 b s.dir <;> cases up 1 b (step s).dir <;> norm_num

/-- Only the N sites on the chosen diagonal contribute paint error. -/
theorem paint (hb : Sign 1 b) (stay : ∀ i < n, InBoard N N (run s i).pos) (j : ℤ) :
    (visits N b s n j : ℤ) ≤ straightTwice N b s n j + N := by
  let w : ℤ := if b = 1 then 1-(N:ℤ) else 0
  let B := (Finset.Ico (0:ℤ) N).image (fun y => (j - b*y - w,y))
  have small : B.card ≤ N := card_image_le.trans (by simp [Int.card_Ico])
  have iff (i : ℕ) (hi : i ∈ range n) :
      (run s i).pos ∈ B ↔ z N b (run s i).pos = j := by
    have hy := (stay i (mem_range.mp hi)).2.2
    simp only [B,mem_image,mem_Ico]
    change _ ↔ 1 * (run s i).pos.1 + b*(run s i).pos.2 + w = j
    constructor
    · rintro ⟨y,_,e⟩
      rw [← e]
      simp; ring_nf
    · intro h
      refine ⟨_,hy,Prod.ext ?_ rfl⟩
      dsimp
      omega
  have ht := tilt_bound_on hb (fun _ => 1) B s n
  simp only [one_mul,abs_one,sum_const,nsmul_eq_mul,mul_one] at ht
  have eq : (straightTwice N b s n j : ℝ) = (visits N b s n j : ℝ) +
      ∑ i ∈ range n, if (run s i).pos ∈ B then tilt 1 b (run s i) else 0 := by
    unfold straightTwice visits
    rw [Int.cast_sum,Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [iff i hi]
    split <;> simp only [Int.cast_zero,Nat.cast_zero,Nat.cast_one,zero_add,tilt_eq hb]
  have e : (visits N b s n j : ℝ) ≤ (straightTwice N b s n j : ℝ) + (N:ℝ) := by
    linarith only [eq,(abs_le.mp ht).1,(show (B.card:ℝ) ≤ N by exact_mod_cast small)]
  exact_mod_cast e

theorem visits_le_residual (hb : Sign 1 b) (stay : ∀ i < n, InBoard N N (run s i).pos)
    (hg : Adjacent N b s n g) (j : ℤ) :
    (visits N b s n j : ℤ) ≤ residual b s n g + N + 2 := by
  have := straight_bound hb hg j
  have := paint hb stay j
  omega

def levels (N : ℕ) := Finset.Icc (1-(N:ℤ)) ((N:ℤ)-1)

theorem card_levels (N : ℕ) : (levels N).card = 2*N-1 := by
  rw [levels,Int.card_Icc]
  omega

theorem sum_visits (hb : Sign 1 b) (stay : ∀ i < n, InBoard N N (run s i).pos) :
    ∑ j ∈ levels N, visits N b s n j = n := by
  unfold visits
  rw [sum_comm]
  have inside (i : ℕ) (hi : i ∈ range n) : z N b (run s i).pos ∈ levels N := by
    have := abs_le.mp (level_bound hb (stay i (mem_range.mp hi)))
    rw [levels,mem_Icc]
    omega
  calc
    _ = ∑ _i ∈ range n, (1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single_of_mem _ (inside i hi), if_pos rfl]
      intro j _ ne
      exact if_neg (Ne.symm ne)
    _ = _ := by simp

private theorem prior (ht : FirstExit N N s t) : ∀ i < t-1, InBoard N N (run s i).pos := by
  intro i hi
  by_contra out
  have := ht.2 out
  omega

/-- This is the open hypothesis. One projection is chosen for the entire run. -/
def Peak (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    ∃ b, Sign 1 b ∧ ∀ j, visits N b s (t-1) j ≤ C*N^2

theorem peak_of_reversal {C : ℕ} (h : Reversal.Budget C) : Peak (C+3) := by
  intro N s t hs ht
  obtain ⟨b,g,hb,hg,hR⟩ := h N s t hs ht
  refine ⟨b,hb,fun j => ?_⟩
  have hN : 1 ≤ (N:ℤ) := by
    have h0 := hs.1
    unfold InBoard at h0
    omega
  have h1 := visits_le_residual hb (prior ht) hg j
  have h2 : (visits N b s (t-1) j : ℤ) ≤ ((C:ℤ)+3)*N^2 := by
    nlinarith [show (N:ℤ) ≤ (N:ℤ)^2 by nlinarith]
  exact_mod_cast h2

theorem time_of_peak {K : ℕ} (hb : Sign 1 b) (ht : FirstExit N N s t)
    (hk : ∀ j, visits N b s (t-1) j ≤ K) :
    t ≤ 1 + (2*N-1)*K := by
  have h : t-1 ≤ (2*N-1)*K := by
    calc
      _ = ∑ j ∈ levels N, visits N b s (t-1) j := (sum_visits hb (prior ht)).symm
      _ ≤ ∑ _j ∈ levels N, K := sum_le_sum fun j _ => hk j
      _ = _ := by rw [sum_const,card_levels,smul_eq_mul]
  omega

theorem cubic_of_peak {C : ℕ} (h : Peak C) (N : ℕ) :
    unrestrictedSquareExit N ≤ 1 + 2*C*N^3 := by
  by_cases ne : (allSquareExits N).Nonempty
  · have finite : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have att : unrestrictedSquareExit N ∈ allSquareExits N := Nat.sSup_mem ne finite.bddAbove
    obtain ⟨s,hs,ht⟩ := att
    obtain ⟨b,hb,hk⟩ := h N s _ hs ht
    calc
      _ ≤ 1 + (2*N-1)*(C*N^2) := time_of_peak hb ht hk
      _ ≤ 1 + (2*N)*(C*N^2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = _ := by ring
  · simp [unrestrictedSquareExit,Set.not_nonempty_iff_eq_empty.mp ne]

/-- A single board forces a quadratic peak in each of the two projections. -/
theorem quadratic_needed (N : ℕ) (hN : 76 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧
      ∀ b, Sign 1 b → ∃ j, N^2 ≤ 16 * visits N b s (t-1) j := by
  obtain ⟨s,t,hs,ht,lo,_,_⟩ := Twin.cubic_both N hN
  refine ⟨s,t,hs,ht,?_⟩
  intro b hb
  by_contra! h
  have small : 16*(t-1) ≤ 2*N*N^2 := by
    calc
      _ = 16*∑ j ∈ levels N, visits N b s (t-1) j := by rw [sum_visits hb (prior ht)]
      _ ≤ ∑ _j ∈ levels N, N^2 := by rw [mul_sum]; exact sum_le_sum fun j _ => (h j).le
      _ ≤ _ := by rw [sum_const,card_levels,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have big : 2*N*N^2+16 < 4*(N-9)^3 := by
    set m := N-9
    have eq : N = m+9 := by omega
    rw [eq]
    have ge : 67 ≤ m := by omega
    nlinarith [Nat.mul_le_mul_right (m^2) ge, Nat.mul_le_mul_right m ge]
  omega

end Langton.DiagonalVisits
