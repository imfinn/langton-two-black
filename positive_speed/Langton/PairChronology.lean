import Langton.PairSquare

/-!
# The ordered reads of diagonally adjacent squares

Reads two moves apart are in consecutive columns and consecutive rows.
When their colors differ, a directional coordinate with a one-bit phase
increases by one. Thus it suffices to count equal reads in these pairs.
Counting just the rarer of white-white and black-black suffices, by the
change of total paint. The quadratic bound on that count is a hypothesis.
-/

namespace Langton.PairChronology
open Finset SquareSeam

/-- Only pairs whose two reads precede the exit are included. -/
def twins (s : State) (t : ℕ) (b : Bool) : ℕ :=
  ∑ i ∈ range (t-2), if read s i = b ∧ read s (i+2) = b then 1 else 0

def rarer (s : State) (t : ℕ) := min (twins s t false) (twins s t true)

theorem neighbors (s : State) (i : ℕ) :
    |(run s (i+2)).pos.1 - (run s i).pos.1| = 1 ∧
    |(run s (i+2)).pos.2 - (run s i).pos.2| = 1 := by
  have p : (run s (i+2)).pos =
      (run s i).pos + vec (turn (read s i) (run s i).dir) +
       vec (turn (read s (i+1)) (turn (read s i) (run s i).dir)) := rfl
  rw [p]
  cases (run s i).dir <;> cases read s i <;> cases read s (i+1) <;>
    simp [turn,left,right,vec]

def coordinate (N : ℕ) (p : Point) : Dir → ℤ
  | .east => p.1
  | .north => p.2
  | .west => N-1-p.1
  | .south => N-1-p.2

/-- If the two turns differ, the second move resumes the incoming
heading. Otherwise the first move is the one along the chosen axis. -/
def progress (N : ℕ) (p : Point) (d : Dir) (a b : Bool) : ℤ :=
  if a = b then 2 * coordinate N p (turn a d) + 1 else 2 * coordinate N p d

theorem advances (N : ℕ) (p : Point) (d : Dir) (a b c : Bool) (h : a ≠ c) :
    progress N (p + vec (turn a d)) (turn a d) b c = progress N p d a b + 1 := by
  cases a <;> cases c <;> try contradiction
  all_goals cases b <;> cases d <;>
    simp [progress,turn,vec,coordinate,left,right] <;> omega

def clock (N : ℕ) (s : State) (i : ℕ) :=
  progress N (run s i).pos (run s i).dir (read s i) (read s (i+1))

theorem bounded {N : ℕ} {s : State} {i : ℕ} (h : InBoard N N (run s i).pos) :
    0 ≤ clock N s i ∧ clock N s i < 2*(N:ℤ) := by
  unfold InBoard at h
  have bound (d : Dir) : 0 ≤ coordinate N (run s i).pos d ∧
      coordinate N (run s i).pos d < N := by cases d <;> simp [coordinate] <;> omega
  unfold clock progress
  have := bound (run s i).dir
  have := bound (turn (read s i) (run s i).dir)
  split <;> omega

def hits (s : State) (q : ℕ) : ℕ :=
  ∑ i ∈ range q, if read s i = read s (i+2) then 1 else 0

theorem hits_eq (s : State) (t : ℕ) : hits s (t-2) = twins s t false + twins s t true := by
  unfold hits twins
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases read s i <;> cases read s (i+2) <;> decide

theorem run_bound {N : ℕ} (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) :
    (q:ℤ) ≤ clock N s q + 2 * (N:ℤ) * (hits s q:ℤ) := by
  induction q with
  | zero =>
    simpa [hits] using (bounded (stay 0 le_rfl)).1
  | succ q ih =>
    specialize ih (fun j hj => stay j (by omega))
    have hb := bounded (stay q (by omega))
    have ha := bounded (stay (q+1) le_rfl)
    have H : hits s (q+1) = hits s q + if read s q = read s (q+2) then 1 else 0 :=
      sum_range_succ ..
    rw [H,Nat.cast_add,Nat.cast_add,mul_add]
    split
    · simp only [Nat.cast_one,mul_one]; omega
    · rename_i h
      have g : clock N s (q+1) = clock N s q + 1 :=
        advances N (run s q).pos (run s q).dir _ _ _ h
      simp only [Nat.cast_zero,mul_zero]; omega

/-- No outside paint or starting-pose assumption is needed. -/
theorem time_bound {N t : ℕ} {s : State} (ht : FirstExit N N s t) :
    t ≤ 2*N*(twins s t false + twins s t true + 1)+1 := by
  by_cases h : t = 0
  · omega
  have hp : ∀ j ≤ t-2, InBoard N N (run s j).pos := fun j hj =>
    PairGate.prior ht (by omega) j (by omega)
  have hh := run_bound s _ hp
  have hb := bounded (hp _ le_rfl)
  rw [hits_eq] at hh
  rw [mul_add,mul_one]
  have u : (t-2:ℕ) < 2*N*(twins s t false + twins s t true) + 2*N := by
    exact_mod_cast (show ((t-2:ℕ):ℤ) <
      2*(N:ℤ)*((twins s t false + twins s t true:ℕ):ℤ)+2*N by omega)
  omega

def mass (N : ℕ) (s : State) : ℤ :=
  ∑ p ∈ range N ×ˢ range N, if s.board (p.1,p.2) then 1 else 0

def tone (b : Bool) : ℤ := if b then -1 else 1

theorem mass_range (N : ℕ) (s : State) : 0 ≤ mass N s ∧ mass N s ≤ (N:ℤ)^2 := by
  unfold mass
  constructor
  · apply sum_nonneg; intro p _; split <;> norm_num
  · calc
      _ ≤ ∑ _p ∈ range N ×ˢ range N, (1:ℤ) := by
        apply sum_le_sum; intro p _; split <;> norm_num
      _ = _ := by simp [sq]

theorem mass_step {N : ℕ} {s : State} (h : InBoard N N s.pos) :
    mass N (step s) - mass N s = tone (s.board s.pos) := by
  have p : (s.pos.1.toNat,s.pos.2.toNat) ∈ range N ×ˢ range N := by
    simp only [mem_product,mem_range]
    unfold InBoard at h
    omega
  unfold mass
  rw [← sum_sub_distrib,sum_eq_single_of_mem _ p]
  · simp only [Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2.2.1,Prod.mk.eta,step,↓reduceIte]
    cases s.board s.pos <;> rfl
  · rintro ⟨x,y⟩ _ hn
    have ne : ((x:ℤ),(y:ℤ)) ≠ s.pos := by
      intro he
      have x' : (x:ℤ) = s.pos.1 := congrArg Prod.fst he
      have y' : (y:ℤ) = s.pos.2 := congrArg Prod.snd he
      apply hn
      simp only [Prod.mk.injEq]; omega
    simp only [step,if_neg ne,sub_self]

def balance (N : ℕ) (s : State) (q : ℕ) :=
  2*mass N (run s q) + tone (read s q) + tone (read s (q+1))

theorem balance_eq {N : ℕ} (s : State) (q : ℕ)
    (stay : ∀ j < q, InBoard N N (run s j).pos) :
    balance N s q - balance N s 0 =
      2*((twins s (q+2) false:ℤ) - twins s (q+2) true) := by
  induction q with
  | zero => simp [twins]
  | succ q ih =>
    specialize ih (fun j hj => stay j (by omega))
    have h : mass N (run s (q+1)) - mass N (run s q) = tone (read s q) :=
      mass_step (stay q (by omega))
    have count (b : Bool) : twins s (q+1+2) b = twins s (q+2) b +
      (if read s q = b ∧ read s (q+2) = b then 1 else 0) := by
      simp only [twins,Nat.add_sub_cancel,sum_range_succ (n:=q)]
    rw [count,count true,Nat.cast_add,Nat.cast_add]
    unfold balance at ih ⊢
    cases a : read s q <;> cases b : read s (q+2) <;>
      simp [a,b,tone] at ih h ⊢ <;> omega

theorem balance_range (N : ℕ) (s : State) (q : ℕ) :
    -2 ≤ balance N s q ∧ balance N s q ≤ 2*(N:ℤ)^2+2 := by
  unfold balance tone
  have := mass_range N (run s q)
  split_ifs <;> omega

theorem imbalance {N t : ℕ} {s : State} (ht : FirstExit N N s t) :
    twins s t false + twins s t true ≤ 2 * rarer s t + N^2 + 2 := by
  by_cases small : t < 2
  · simp [twins,show t-2 = 0 by omega]
  have h := balance_eq (N:=N) s (t-2) (fun j hj =>
    PairGate.prior ht (by omega) j (by omega))
  rw [Nat.sub_add_cancel (by omega : 2 ≤ t)] at h
  have := balance_range N s (t-2)
  have := balance_range N s 0
  have he : (N:ℤ)^2 = ↑(N^2:ℕ) := by norm_cast
  unfold rarer; omega

theorem rarer_bound {N t : ℕ} {s : State} (ht : FirstExit N N s t) :
    t ≤ 2*N*(2*rarer s t + N^2 + 3) + 1 :=
  (time_bound ht).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (by have := imbalance ht; omega)) _)

end Langton.PairChronology
