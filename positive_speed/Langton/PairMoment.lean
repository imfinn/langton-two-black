import Langton.PairReturn

/-!
# Accounting for two adjacent columns

The centered, doubled vertical moment is measured in both columns.
The head correction makes all moves internal to the pair cost exactly
zero. The two outside events of a complete return from the right pay
4 times the absolute vertical displacement minus 2.
-/
namespace Langton.PairGate
open BoardUpper Finset

def level (N : ℕ) (y : ℤ) : ℤ := 2*y+1-N

def ink (h b : Bool) (v : ℤ) : ℤ := if b then (if h then -v else v) else 0

def column (N : ℕ) (x : ℤ) (s : State) : ℤ :=
  ∑ j ∈ range N, ink (decide (checker N false s = (x+4-j)%2)) (s.board (x,j)) (level N j)

def moment (N : ℕ) (w : ℤ) (s : State) := column N w s + column N (w+1) s

def delta (N : ℕ) (s : State) :=
  ink (horizontal s.dir) (!(s.board s.pos)) (level N s.pos.2) -
  ink (horizontal s.dir) (s.board s.pos) (level N s.pos.2)

theorem column_step {N : ℕ} (x : ℤ) (s : State) (h : InBoard N N s.pos) :
    column N x (step s) - column N x s = if s.pos.1 = x then delta N s else 0 := by
  unfold column
  rw [checker_step, ← sum_sub_distrib]
  have mem : s.pos.2.toNat ∈ range N := by unfold InBoard at h; rw [mem_range]; omega
  rw [sum_eq_single_of_mem s.pos.2.toNat mem]
  · rw [Int.toNat_of_nonneg h.2.2.1]
    by_cases touch : s.pos.1 = x
    · have this : (x,s.pos.2) = s.pos := by rw [← touch]
      have axis : decide (checker N false s = (x + 4 - s.pos.2) % 2)
          = horizontal s.dir := by
        unfold checker
        cases a : horizontal s.dir <;> simp [BoardUpper.project,height,a,touch] <;> omega
      rw [axis,this,if_pos touch]
      simp [step,delta]
    · have this : (x,s.pos.2) ≠ s.pos := fun eq => touch (congrArg Prod.fst eq).symm
      simp only [step,if_neg this,if_neg touch,sub_self]
  · intro j _ hj
    have this : (x,(j:ℤ)) ≠ s.pos := by
      intro eq
      have z : (j:ℤ) = s.pos.2 := congrArg Prod.snd eq
      omega
    simp only [step,if_neg this,sub_self]

theorem moment_step {N : ℕ} (w : ℤ) (s : State) (h : InBoard N N s.pos) :
    moment N w (step s) - moment N w s = if inside w s then delta N s else 0 := by
  unfold moment inside
  rw [add_sub_add_comm, column_step w s h,column_step (w+1) s h]
  split_ifs <;> omega

-- The same centered height sum as in SquareBoundary.
private theorem heights (N : ℕ) :
    (∑ j ∈ range N, |level N (j:ℤ)|) = 2 * ((N*N/4:ℕ):ℤ) := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      specialize ih k (by omega)
      rw [sum_range_succ,sum_range_succ']
      have level_step (j : ℕ) : level (k+2) (↑(j+1)) = level k (↑j) := by
        unfold level
        omega
      simp_rw [level_step,ih]
      have sq : (k+2)*(k+2) = k*k + 4*k + 4 := by ring
      unfold level
      rw [sq, abs_of_nonpos (by omega), abs_of_nonneg (by omega)]
      omega

theorem column_bound (N : ℕ) (x : ℤ) (s : State) (i j : ℕ) :
    column N x (run s i) - column N x (run s j) ≤ 2 * ((N*N/4:ℕ):ℤ) := by
  rw [← heights]
  unfold column
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  rw [checker_run,checker_run]
  unfold ink
  split_ifs <;> simp [neg_le_abs,le_abs_self]

theorem moment_bound (N : ℕ) (w : ℤ) (s : State) (i j : ℕ) :
    moment N w (run s i) - moment N w (run s j) ≤ 4 * ((N*N/4:ℕ):ℤ) := by
  unfold moment
  have := column_bound N w s i j
  have := column_bound N (w+1) s i j
  omega

def entry (N : ℕ) (y : ℤ) (a : Bool) : ℤ := -2 * orient a (level N y) - 1
def leave (N : ℕ) (s : State) : ℤ :=
  2 * orient (decide (s.dir = .north)) (level N s.pos.2) - 1

def head (N : ℕ) (w : ℤ) (s : State) : ℤ :=
  if s.pos.1 = w then
    match s.dir with
    | .west => 1
    | .east => -entry N s.pos.2 (s.board s.pos)
    | .north => level N s.pos.2 - 1
    | .south => -level N s.pos.2 - 1
  else if s.pos.1 = w+1 then
    match s.dir with
    | .east => -1
    | .west => entry N s.pos.2 (!(s.board s.pos))
    | .north => -level N s.pos.2 + 1
    | .south => level N s.pos.2 + 1
  else 0

def score (N : ℕ) (w : ℤ) (s : State) := moment N w s + head N w s

theorem outside {w : ℤ} {s : State} (N : ℕ) (ho : ¬inside w s) :
    score N w s = moment N w s := by
  unfold inside at ho
  simp [score,head,not_or.mp ho]

theorem internal {w : ℤ} {s : State} {N : ℕ} (h : InBoard N N s.pos)
    (a : inside w s) (b : inside w (step s)) :
    score N w (step s) = score N w s := by
  suffices hh : delta N s + head N w (step s) - head N w s = 0 by
    unfold score
    have e := moment_step w s h
    rw [if_pos a] at e
    omega
  have p : (step s).pos = s.pos + vec (turn (s.board s.pos) s.dir) := rfl
  have d : (step s).dir = turn (s.board s.pos) s.dir := rfl
  unfold inside at b
  unfold head
  rw [p,d]
  rw [p] at b
  rcases a with ha|ha <;> cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [ha,hd,hc,turn,vec,left,right,delta,ink,entry,orient,horizontal,level] at b ⊢ <;> omega

theorem departure {w : ℤ} {s : State} {N : ℕ} (h : InBoard N N s.pos)
    (a : inside w s) (b : ¬inside w (step s)) :
    ((step s).pos.1 = w+2 ∧ score N w (step s) - score N w s = leave N s) ∨
    ((step s).pos.1 = w-1 ∧ score N w (step s) - score N w s = -leave N s) := by
  rw [outside N b]
  have eq : moment N w (step s) - score N w s = delta N s - head N w s := by
    unfold score
    rw [← sub_sub,moment_step w s h,if_pos a]
  rw [eq]
  have p : (step s).pos = s.pos + vec (turn (s.board s.pos) s.dir) := rfl
  unfold inside at b
  rw [p] at b ⊢
  rcases a with ha|ha <;> cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [ha,hd,hc,turn,vec,left,right,delta,ink,head,entry,leave,orient,horizontal,level] at b ⊢ <;> omega

theorem arrival {w : ℤ} {s : State} {N : ℕ} (h : InBoard N N s.pos)
    (a : ¬inside w s) (b : inside w (step s)) :
    (s.pos.1 = w+2 ∧ (step s).pos.1 = w+1 ∧ (step s).dir = .west ∧
      score N w (step s) - score N w s = entry N (step s).pos.2 (!((step s).board (step s).pos))) ∨
    (s.pos.1 = w-1 ∧ (step s).pos.1 = w ∧
      score N w (step s) - score N w s = -entry N (step s).pos.2 ((step s).board (step s).pos)) := by
  have eq : score N w (step s) - score N w s = head N w (step s) := by
    rw [outside N a]
    unfold score
    have hh := moment_step w s h
    rw [if_neg a] at hh
    omega
  rw [eq]
  have p : (step s).pos.1 = s.pos.1 + (vec (step s).dir).1 := rfl
  unfold inside at a b
  unfold head
  cases hd : (step s).dir <;> simp [p,hd,vec] at b ⊢ <;> split_ifs <;> omega

end Langton.PairGate
