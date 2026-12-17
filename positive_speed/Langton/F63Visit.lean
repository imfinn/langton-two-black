import Langton.F63Concat

/-!
# C72 §§2–3. Cutting a two-row visit into flat pieces

A visit starts and ends with at most one unpaired call. Within its
paired portion we cut at the last reflection and recurse to the left.
Each reflection is one event with two uncovered calls. At most three
transmission phases remain. The phase tiling estimate supplies two
events and 4(n-1) uncovered calls per phase.
-/

namespace Langton.F63.Traffic
open Finset

variable {c : State} {x y : ℤ} {W n A m i j : ℕ}

/-- The incoming axis is horizontal at each complete pair, including
the pairs which reflect. The two calls use the same column. -/
private theorem pair_motion (h : Visit c m y) (i : ℕ) :
    (vx c i = 1 ∨ vx c i = -1) ∧ (run c (2*i+1)).pos.1 = px c i := by
  have axis : (run c (2*i)).dir = .east ∨ (run c (2*i)).dir = .west := by
    induction i with
    | zero => exact h.arrival
    | succ i ih =>
      rw [Nat.mul_succ, next_dir, next_dir]
      rcases ih with e|e <;> rw [e] <;>
        cases read c (2*i) <;> cases read c (2*i+1) <;> decide
  unfold vx px
  have stepX : (run c (2*i+1)).pos = (run c (2*i)).pos +
      vec (turn (read c (2*i)) (run c (2*i)).dir) := rfl
  rw [stepX]
  rcases axis with e|e <;> rw [e] <;> cases read c (2*i) <;>
    simp [vec,turn,left,right]

private theorem shift_column {u : ℕ} {p : ℤ} (h : Column (run c A) u p y) :
    Column c (A+u) p y := by
  constructor
  · simpa only [←run_add,Nat.add_assoc] using h.sites
  · simpa only [read,←run_add,Nat.add_assoc] using h.white

private theorem same_phase (ij : i ≤ j) (skip : ∀ k, i ≤ k → k < j → ¬ Reflect c k) :
    phase c i = phase c j := by
  unfold phase
  congr 1
  ext k
  simp only [mem_filter,mem_range]
  exact ⟨fun h => ⟨by omega,h.2⟩,
    fun h => ⟨lt_of_not_ge (fun le => skip k le h.1 h.2),h.2⟩⟩

/-- Embed the local pair indices back into the original observation
and invoke the tiling estimate for a monotone phase. -/
private theorem straight_cut (tile : PhaseCut c x y W n)
    (vis : Visit (run c A) m y)
    (inside : ∀ t, A ≤ t → t < A+2*m → InRect x y W (run c t).pos)
    (ij : i ≤ j) (jm : j ≤ m)
    (skip : ∀ k, i ≤ k → k < j → ¬ Reflect (run c A) k) :
    Cut c x y W n (A+2*i) (A+2*j) 2 (4*(n-1)) := by
  have eq : A+2*j = A+2*i + 2*(j-i) := by omega
  rw [eq]
  apply tile _ _ _ (pair_motion vis i).1
  intro u hu
  have hj : j-1 < m := by omega
  have ph : phase (run c A) i = phase (run c A) (j-1) :=
    same_phase (by omega) (fun k l r => skip k l (by omega))
  obtain ⟨col,vel,pos⟩ := vis.straight hj (skip _ (by omega) (by omega)) ph (i+u)
    (by omega) (by omega)
  have val : ((↑(i+u) : ℤ) - i) = (u:ℤ) := by omega
  rw [val] at pos
  rw [pos] at col
  have align : A+2*i+2*u = A+2*(i+u) := by omega
  rw [align]
  refine ⟨?_,?_,inside _ (by omega) (by omega)⟩
  · have origin : (run c (A+2*i)).pos.1 = px (run c A) i := by rw [run_add]; rfl
    rw [origin]
    exact shift_column col
  · rw [run_add]
    exact vel

/-- Take off the final reflection before q and reduce the budget by one. -/
private theorem last_reflection {q : ℕ} (someR : 0 < phase c q) :
    ∃ k, k < q ∧ phase c k < phase c q ∧
      ∀ i, k+1 ≤ i → i < q → ¬ Reflect c i := by
  let F := fun t => read c (2*t) = read c (2*t+1)
  let U := (range q).filter F
  have ex : U.Nonempty := card_pos.mp someR
  let k := U.max' ex
  have here : k ∈ U := max'_mem U ex
  have lt := mem_range.mp (mem_filter.mp here).1
  refine ⟨k,lt,?_,?_⟩
  · apply card_lt_card
    refine ⟨filter_subset_filter _ (range_mono lt.le),?_⟩
    intro sub
    exact lt_irrefl k (mem_range.mp (mem_filter.mp (sub here)).1)
  · intro i l r bad
    have ub : i ≤ k := le_max' U i (mem_filter.mpr ⟨mem_range.mpr r,bad⟩)
    omega


private theorem pair_event (c : State) (x : ℤ) (W n : ℕ)
    (vis : Visit (run c A) m y) (k : ℕ) :
    Cut c x y W n (A+2*k) (A+2*(k+1)) 1 2 := by
  have same (t : ℕ) (l : A+2*k ≤ t) (u : t < A+2*(k+1)) :
      tileAt c x n (A+2*k) = tileAt c x n t := by
    rcases show t = A+2*k ∨ t = A+(2*k+1) by omega with rfl|rfl
    · rfl
    · unfold tileAt
      rw [run_add c A (2*k), run_add c A (2*k+1),(pair_motion vis k).2]
      rfl
  have width : A + 2*(k+1) - (A+2*k) = 2 := by omega
  have h := Cut.event (y:=y) (W:=W) (by omega) same
  rw [width] at h
  exact h

/-- With at most p reflections there are at most p+1 transmission
phases. The induction uses an upper bound, so an empty phase is fine. -/
private theorem paired_cut (hn : 2 ≤ n) (tile : PhaseCut c x y W n)
    (vis : Visit (run c A) m y)
    (inside : ∀ t, A ≤ t → t < A+2*m → InRect x y W (run c t).pos) :
    Cut c x y W n A (A+2*m) 8 (12*n-8) := by
  have no_reflection (q : ℕ) (hq : q ≤ m) (none : phase (run c A) q = 0) :
      Cut c x y W n A (A+2*q) 2 (4*(n-1)) := by
    apply straight_cut tile vis inside (i:=0) (Nat.zero_le q) hq
    intro k _ lt bad
    have pos : 0 < phase (run c A) q :=
      card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr lt,bad⟩⟩
    omega
  have pay (p q : ℕ) (hq : q ≤ m) (cnt : phase (run c A) q ≤ p) :
      Cut c x y W n A (A+2*q) (2+3*p) (4*(n-1)+p*(2+4*(n-1))) := by
    induction p generalizing q with
    | zero =>
      simpa using no_reflection q hq (by omega)
    | succ p ih =>
      by_cases none : phase (run c A) q = 0
      · exact Cut.mono (no_reflection q hq none) (by omega) (by omega)
      obtain ⟨k,lt,less,skip⟩ := last_reflection (show 0 < phase (run c A) q by omega)
      have lhs := ih k (by omega) (by omega)
      have mid := pair_event c x W n vis k
      have rhs := straight_cut tile vis inside (show k+1 ≤ q from lt) hq skip
      have low := Cut.add (by omega) (by omega) (by omega) lhs mid
      have result := Cut.add (by omega) (by omega) (by omega) low rhs
      exact Cut.mono result (by omega) (by rw [Nat.succ_mul p (2+4*(n-1))];omega)
  exact Cut.mono (pay 2 m le_rfl (vis.phase_bound le_rfl)) (by omega) (by omega)

private theorem single (c : State) (x y : ℤ) (W n : ℕ)
    {a b : ℕ} (ab : a ≤ b) (len : b ≤ a+1) : Cut c x y W n a b 1 1 := by
  refine Cut.mono (Cut.event ab ?_) le_rfl (by omega)
  intro i l r
  rw [show i=a by omega]

/-- A complete visit costs at most ten interruption events and
12n−6 uncovered calls, including both clipped endpoints. -/
theorem visit_cut (c : State) (x y : ℤ) (W n : ℕ) (hn : 2 ≤ n)
    (tile : PhaseCut c x y W n) : VisitCut c x y W n := by
  intro a b ab inside
  have rows (t : ℕ) (lt : t < b-a) :
      y ≤ (run (run c a) t).pos.2 ∧ (run (run c a) t).pos.2 ≤ y+1 := by
    rw [←run_add]
    have := (inside (a+t) (by omega) (by omega)).2.2
    omega
  obtain ⟨u,m,v,ul,vl,len,ok⟩ := clip (run c a) (b-a) y rows
  rw [←run_add] at ok
  have start := single c x y W n (show a ≤ a+u by omega) (by omega)
  have finish := single c x y W n (show a+u+2*m ≤ b by omega) (by omega)
  have body : Cut c x y W n (a+u) (a+u+2*m) 8 (12*n-8) := by
    rcases ok with rfl|vis
    · exact Cut.mono (Cut.empty c x y W n (a+u)) (by omega) (by omega)
    · exact paired_cut hn tile vis (fun t l r => inside t (by omega) (by omega))
  have low := Cut.add (by omega) (by omega) (by omega) start body
  have result := Cut.add (by omega) (by omega) (by omega) low finish
  exact result.mono (by omega) (by omega)

end Langton.F63.Traffic
