import Langton.DiagonalPaint
import Langton.SquareSeam

/-!
# Cancel opposite reversals at the same or neighboring diagonal levels

Project onto either x+y or x−y. A reversal has signed velocity drop +2
or −2. Assign each turn to its own level or an adjacent half-integer,
allowing a different choice on each visit. Only the net drop within each
group is charged at full cost. The change in total paint controls the
rounding cost. The uniform bound on the residual is a separate hypothesis.
-/
namespace Langton.Reversal
open Diagonal Finset

def z (N : ℕ) (b : ℤ) (p : Point) : ℤ :=
  k 1 b p + if b = 1 then 1-(N:ℤ) else 0

def v (b : ℤ) (s : State) := k 1 b (vec s.dir)
def drop (b : ℤ) (s : State) := v b s - v b (step s)
def momentum (N : ℕ) (b : ℤ) (s : State) := z N b s.pos * v b s

/-- The centers are doubled to allow half-integers. -/
def Adjacent (N : ℕ) (b : ℤ) (s : State) (n : ℕ) (g : ℕ → ℤ) :=
  ∀ i < n, |2*z N b (run s i).pos - g i| ≤ 1

def residual (b : ℤ) (s : State) (n : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ j ∈ (range n).image g, |∑ i ∈ (range n).filter (fun i => g i = j), drop b (run s i)|

variable {N : ℕ} {b : ℤ} {s : State} {n : ℕ} {g : ℕ → ℤ}

theorem step_identity (hb : Sign 1 b) (N : ℕ) (s : State) :
    momentum N b (step s) - momentum N b s + z N b s.pos * drop b s = 1 := by
  have move : z N b (step s).pos = z N b s.pos + v b (step s) := by
    simp only [z,step,k,v,Prod.fst_add,Prod.snd_add]
    ring
  unfold momentum drop
  rw [move]
  have u : v b (step s) = 1 ∨ v b (step s) = -1 := by
    rw [v,k_vec hb]; split <;> simp
  rcases u with h|h <;> rw [h] <;> ring

theorem identity (hb : Sign 1 b) (N : ℕ) (s : State) (n : ℕ) :
    (n:ℤ) = momentum N b (run s n) - momentum N b s +
      ∑ i ∈ range n, z N b (run s i).pos * drop b (run s i) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [sum_range_succ,run,Nat.cast_succ,ih]
    linarith only [step_identity hb N (run s n)]

theorem level_bound (hb : Sign 1 b) {p : Point} (hp : InBoard N N p) :
    |z N b p| ≤ (N:ℤ)-1 := by
  unfold InBoard at hp
  rcases hb.2 with rfl|rfl <;> simp [z,k,abs_le] <;> omega

theorem momentum_bound (hb : Sign 1 b) (hp : InBoard N N s.pos) :
    |momentum N b s| ≤ (N:ℤ)-1 := by
  rw [momentum,abs_mul,v,k_vec hb]
  split <;> simpa using level_bound hb hp

private theorem tilt_drop (hb : Sign 1 b) (s : State) :
    (↑|drop b s| : ℝ) = 1 - tilt 1 b s := by
  simp only [drop,v,k_vec hb,tilt]
  cases up 1 b s.dir <;> cases up 1 b (step s).dir <;> norm_num

/-- Each diagonal reversal costs two. The number of reversals differs
from half the duration by at most half the board area. -/
theorem drop_bound (hb : Sign 1 b) (stay : ∀ i < n, InBoard N N (run s i).pos) :
    (∑ i ∈ range n, |drop b (run s i)|) ≤ (n:ℤ)+(N:ℤ)^2 := by
  let I := Finset.Ico (0:ℤ) N
  have mem (i : ℕ) (hi : i < n) : (run s i).pos ∈ I ×ˢ I := by
    simpa only [mem_product,mem_Ico,I,and_assoc] using stay i hi
  have h := tilt_bound hb (fun _ => 1) (I ×ˢ I) s n mem
  have card : I.card = N := by simp [I,Int.card_Ico]
  simp only [one_mul,abs_one,sum_const,card_product,card,nsmul_eq_mul,mul_one] at h
  have he : (∑ i ∈ range n, (↑|drop b (run s i)|:ℝ)) ≤ (n:ℝ)+(N:ℝ)^2 := by
    simp_rw [tilt_drop hb]
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    push_cast at h
    linarith only [(abs_le.mp h).1]
  exact_mod_cast he

theorem grouped (bound : ∀ i < n, |g i| ≤ 2*(N:ℤ)) (b : ℤ) (s : State) :
    (∑ i ∈ range n, g i * drop b (run s i)) ≤ 2*(N:ℤ)*residual b s n g := by
  have into : ∀ i ∈ range n, g i ∈ (range n).image g :=
    fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to into (fun i => g i * drop b (run s i)),residual,mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  have hu' := bound u (mem_range.mp hu)
  calc
    _ = g u * ∑ i ∈ (range n).filter (fun i => g i = g u), drop b (run s i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu' (abs_nonneg _))

/-- Valid for every such grouping, independent of how it is found. -/
theorem prefix_bound (hb : Sign 1 b) (stay : ∀ i ≤ n, InBoard N N (run s i).pos)
    (hg : Adjacent N b s n g) :
    (n:ℤ) ≤ 4*(N:ℤ)+(N:ℤ)^2 + 2*(N:ℤ)*residual b s n g := by
  have ha := momentum_bound hb (stay 0 (by omega))
  rw [run] at ha
  have he := momentum_bound hb (stay n le_rfl)
  have hd := drop_bound hb (n:=n) (fun i hi => stay i hi.le)
  have bg : ∀ i < n, |g i| ≤ 2*(N:ℤ) := by
    intro i hi
    have := abs_le.mp <| level_bound hb (stay i hi.le)
    have := abs_le.mp <| hg i hi
    rw [abs_le]
    omega
  have hq := grouped bg b s
  have err : (∑ i ∈ range n, (2*z N b (run s i).pos - g i)*drop b (run s i)) ≤
      ∑ i ∈ range n, |drop b (run s i)| := by
    apply sum_le_sum
    intro i hi
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg i (mem_range.mp hi))
  simp_rw [sub_mul,mul_assoc] at err
  rw [sum_sub_distrib,← mul_sum] at err
  linarith only [err,hd,hq,identity hb N s n,(abs_le.mp ha).1,(abs_le.mp he).2]


/-- Ignore the last turn so both endpoints in the telescoping identity are inside. -/
theorem time_bound {t : ℕ} (hb : Sign 1 b) (hs : StartsIn N N s) (ht : FirstExit N N s t)
    (hg : Adjacent N b s (t-1) g) :
    (t:ℤ) ≤ 1 + 4*(N:ℤ)+(N:ℤ)^2 + 2*(N:ℤ)*residual b s (t-1) g := by
  have pos : 0 < t := by
    by_contra! h
    exact ht.1 ((show t = 0 by omega).symm ▸ hs.1)
  have h := prefix_bound hb (n:=t-1) (s:=s) (N:=N) (fun i hi => by
    by_contra out
    have := ht.2 out
    omega) hg
  omega

/-- The choice of projection and the assignments may depend on the entire run. -/
def Budget (C : ℕ) : Prop :=
  ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
    ∃ b g, Sign 1 b ∧ Adjacent N b s (t-1) g ∧ residual b s (t-1) g ≤ (C:ℤ)*N^2

theorem cubic_of_budget {C : ℕ} (h : Budget C) (N : ℕ) :
    unrestrictedSquareExit N ≤ (2*C+6)*N^3 := by
  by_cases ne : (allSquareExits N).Nonempty
  · have finite : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have att : unrestrictedSquareExit N ∈ allSquareExits N := Nat.sSup_mem ne finite.bddAbove
    obtain ⟨s,hs,ht⟩ := att
    obtain ⟨b,g,hb,hg,le⟩ := h N s _ hs ht
    have pn : 1 ≤ (N:ℤ) := by
      have := hs.1
      unfold InBoard at this
      omega
    have q : 1 + 4*(N:ℤ) + (N:ℤ)^2 ≤ 6*(N:ℤ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr pn) (sq_nonneg (N:ℤ))]
    have bound : (unrestrictedSquareExit N:ℤ) ≤ (2*(C:ℤ)+6)*(N:ℤ)^3 := by
      apply (time_bound hb hs ht hg).trans
      calc
        _ ≤ 6*(N:ℤ)^3 + 2*(N:ℤ)*((C:ℤ)*N^2) :=
          add_le_add q (mul_le_mul_of_nonneg_left le (by positivity))
        _ = _ := by ring
    exact_mod_cast bound
  · simp [unrestrictedSquareExit,Set.not_nonempty_iff_eq_empty.mp ne]

end Langton.Reversal
