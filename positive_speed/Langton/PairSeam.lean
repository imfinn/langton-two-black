import Langton.PairCredit

/-! # Crossing transfers between the two sides of any adjacent pair
The endpoint argument charges only the first and last unmatched crossings.
In particular, neither the initial heading nor a partial final visit incurs
a height-dependent loss at a wall.
-/
namespace Langton.PairGate
open BoardUpper SquareSeam

def count (z : ℤ) (s : State) (q : ℕ) : ℤ :=
  tally (fun j => (run s j).pos.1) z q

theorem count_step (z : ℤ) (s : State) (q : ℕ) :
    count z s (q+1) = count z s q + event z (run s q) := by
  simp only [count,tally,run,event,Nat.cast_add]
  split <;> simp

theorem nonneg (z : ℤ) (s : State) (q : ℕ) : 0 ≤ count z s q := Nat.cast_nonneg _

theorem event_bounds (z : ℤ) (s : State) : 0 ≤ event z s ∧ event z s ≤ 1 := by
  unfold event; split <;> omega

def Live (w : ℤ) (s : State) (q : ℕ) : Prop :=
  count (w+2) s q ≠ 0 ∨ w+2 ≤ (run s q).pos.1

theorem credit_sum {N : ℕ} (w : ℤ) (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) (alive : Live w s q) :
    ∃ (i : ℕ) (c : ℤ), Credit N w (run s q) c ∧
      count (w+2) s q ≤ score N w (run s q) - moment N w (run s i) +
        c + 4 * (N:ℤ) * count w s q + 1 := by
  induction q with
  | zero =>
    have out : ¬inside w (run s 0) := by
      have h := alive.resolve_left (by simp [count,tally])
      unfold inside; omega
    exact ⟨0,0,.away out,by rw [outside N out]; simp [count,tally]⟩
  | succ q ih =>
    by_cases on' : Live w s q
    · obtain ⟨i,c,hc,estimate⟩ := ih (fun j hj => stay _ (by omega)) on'
      have h' := stay (q+1) le_rfl
      rw [run] at h'
      obtain ⟨c',hc',g⟩ := hc.advance (stay _ (by omega)) h'
      refine ⟨i,c',hc',?_⟩
      rw [count_step,count_step w,run,mul_add]
      omega
    · unfold Live at on' alive
      push_neg at on'
      have out : ¬inside w (run s (q+1)) := by
        rw [count_step,run,event] at alive
        rw [run]
        unfold inside
        split at alive <;> omega
      refine ⟨q+1,0,.away out,?_⟩
      rw [outside N out, count_step (w+2)]
      have := event_bounds (w+2) (run s q)
      have := mul_nonneg (show 0 ≤ 4*(N:ℤ) by omega) (nonneg w s (q+1))
      omega

theorem outside_bound {N : ℕ} (w : ℤ) (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) (out : w+2 ≤ (run s q).pos.1) :
    count (w+2) s q ≤ 4*((N*N/4:ℕ):ℤ) + 4*(N:ℤ)*count w s q + 1 := by
  obtain ⟨i,c,credit,estimate⟩ := credit_sum w s q stay (.inr out)
  have out' : ¬inside w (run s q) := by unfold inside; omega
  have hz : c = 0 := by cases credit <;> first | rfl | contradiction
  rw [outside N out'] at estimate
  have := moment_bound N w s q i
  omega

/-- Works also for a pair in the interior, charging only crossings at
the opposite edge, two cuts away. A prefix may start or end in the pair. -/
theorem transfer {N : ℕ} (w : ℤ) (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) :
    count (w+2) s q ≤ 4*((N*N/4:ℕ):ℤ) + 4*(N:ℤ)*count w s q + 2 := by
  induction q with
  | zero => simp [count,tally]; positivity
  | succ q ih =>
    have past : ∀ j ≤ q, InBoard N N (run s j).pos := fun j hj => stay j (by omega)
    by_cases out : w+2 ≤ (run s (q+1)).pos.1
    · have := outside_bound w s _ stay out
      omega
    have grows : 4*(N:ℤ)*count w s q ≤ 4*(N:ℤ)*count w s (q+1) := by
      apply mul_le_mul_of_nonneg_left _ (by omega)
      rw [count_step]
      have := event_bounds w (run s q)
      omega
    rw [count_step (w+2)]
    by_cases earlier : w+2 ≤ (run s q).pos.1
    · have := outside_bound w s q past earlier
      have := event_bounds (w+2) (run s q)
      omega
    · specialize ih past
      rw [run] at out
      unfold event
      split <;> omega

theorem wall_bound {N : ℕ} (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) :
    count 2 s q ≤ 4*((N*N/4:ℕ):ℤ) + 2 := by
  have zero : count 0 s q = 0 := by
    induction q with
    | zero => simp [count,tally]
    | succ q ih =>
      have h := (stay q (by omega)).1
      have h' := (stay (q+1) le_rfl).1
      rw [run] at h'
      rw [count_step,ih (fun j hj => stay j (by omega)),event]
      split <;> omega
  simpa [zero] using transfer 0 s q stay

def half (N : ℕ) (p : Point) : Point := (N-1-p.1,N-1-p.2)
def reverse (N : ℕ) (s : State) : State :=
  ⟨fun p => s.board (half N p),half N s.pos,left (left s.dir)⟩

theorem reverse_step (N : ℕ) (s : State) : step (reverse N s) = reverse N (step s) := by
  have inv : Function.Involutive (half N) := fun p => by
    apply Prod.ext <;> simp [half]
  have eq (p : Point) : p = half N s.pos ↔ half N p = s.pos := inv.eq_iff.symm
  have mv (d : Dir) : half N (s.pos + vec d) = half N s.pos + vec (left (left d)) := by
    cases d <;> apply Prod.ext <;> simp [half,vec,left] <;> omega
  have turn' (b : Bool) : turn b (left (left s.dir)) = left (left (turn b s.dir)) := by
    cases b <;> cases s.dir <;> rfl
  simp only [reverse,step,inv s.pos,eq,turn',mv]

theorem reverse_run (N : ℕ) (s : State) (q : ℕ) :
    run (reverse N s) q = reverse N (run s q) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [run,run,ih,reverse_step]

theorem reverse_count (N : ℕ) (z : ℤ) (s : State) (q : ℕ) :
    count z (reverse N s) q = count (N-z) s q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [count_step,count_step,ih,reverse_run,event,event,reverse_step]
    simp only [reverse,half]
    split_ifs <;> omega

theorem reverse_stay {N q : ℕ} {s : State}
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) :
    ∀ j ≤ q, InBoard N N (run (reverse N s) j).pos := by
  intro j hj
  rw [reverse_run]
  have h := stay j hj
  simp only [InBoard,reverse,half] at h ⊢
  omega

theorem prior {N t : ℕ} {s : State} (ht : FirstExit N N s t) (k : 0 < t) :
    ∀ j ≤ t-1, InBoard N N (run s j).pos := by
  intro j h
  by_contra ho
  exact (not_le.mpr (show j < t by omega)) (ht.2 ho)

end Langton.PairGate
