import ShortestHighway.Basic

namespace Highway
namespace Crossing

/-- A cardinal direction also selects an oriented coordinate. -/
def coord : Dir → Pos → Int
  | .east, p => p.1
  | .west, p => -p.1
  | .north, p => p.2
  | .south, p => -p.2

private theorem coord_add (a : Dir) (p v : Pos) :
    coord a (add p v) = coord a p + coord a v := by
  cases a <;> simp [coord, add, Int.neg_add]

/-- From the initial time through time t, record one copy of c on each forward
crossing of the edge c-1 → c. The list is in reverse chronological order. -/
def admissions (a : Dir) (s : State) : Nat → List Int
  | 0 => []
  | t+1 =>
    let next := run s (t+1)
    if next.dir = a then coord a next.pos :: admissions a s t else admissions a s t

private def credit (a : Dir) (s : State) (t : Nat) : Int :=
  2 * ((admissions a s t).length : Int) - coord a (run s t).pos + coord a s.pos

/-- One credit for each move parallel to the chosen axis, in either direction. -/
private def parallel (a d : Dir) : Int :=
  match a, d with
  | .north, .north | .north, .south | .south, .north | .south, .south
  | .east, .east | .east, .west | .west, .east | .west, .west => 1
  | _, _ => 0

private theorem move_credit (a d : Dir) (p : Pos) :
    (if d = a then (2:Int) else 0) - coord a (d.move p) + coord a p = parallel a d := by
  cases a <;> cases d <;> simp [Dir.move, coord, parallel] <;> omega

private theorem credit_succ (a : Dir) (s : State) (t : Nat) :
    credit a s (t+1) = credit a s t + parallel a (run s (t+1)).dir := by
  have hmove : (run s (t+1)).pos = (run s (t+1)).dir.move (run s t).pos := rfl
  have h := move_credit a (run s (t+1)).dir (run s t).pos
  rw [← hmove] at h
  unfold credit
  rw [admissions]
  by_cases e : (run s (t+1)).dir = a <;> simp [e] at h ⊢ <;> omega

private theorem pair_parallel (a d : Dir) (b : Bool) :
    parallel a d + parallel a (d.turn b) = 1 := by
  cases a <;> cases d <;> cases b <;> rfl

private theorem credit_bound (a : Dir) (s : State) (t : Nat) :
    2 * credit a s t ≤ (t : Int) + 1 := by
  match t with
  | 0 => simp [credit, admissions, run] <;> omega
  | 1 =>
    rw [credit_succ]
    have h : parallel a (run s 1).dir ≤ 1 := by cases a <;> cases (run s 1).dir <;> decide
    have hz : credit a s 0 = 0 := by simp [credit, admissions, run] <;> omega
    change 2 * (credit a s 0 + parallel a (run s 1).dir) ≤ 1 + 1
    omega
  | t+2 =>
    have ih := credit_bound a s t
    rw [credit_succ, credit_succ]
    have h := pair_parallel a (run s (t+1)).dir ((run s (t+1)).board (run s (t+1)).pos)
    change parallel a (run s (t+1)).dir + parallel a (run s (t+1+1)).dir = 1 at h
    omega

private theorem count_interval (count n : Nat) (base : Int) (xs : List Int)
    (h : ∀ i : Nat, i < n → count ≤ xs.count (base + (i : Int))) :
    count * n ≤ xs.length := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    let key := base + (n : Int)
    let rest := xs.filter fun x => x != key
    have hrest : ∀ i : Nat, i < n → count ≤ rest.count (base + (i : Int)) := by
      intro i hi
      have hne : base + (i : Int) ≠ key := by dsimp [key]; omega
      dsimp [rest]
      rw [List.count_filter (by simpa using hne)]
      exact h i (by omega)
    have hcount := ih rest hrest
    have hlast := h n (by omega)
    have split_count (ls : List Int) :
        ls.length = ls.count key + (ls.filter (· != key)).length := by
      induction ls with
      | nil => simp
      | cons x xs hi =>
        by_cases e : x = key <;> simp [e] at * <;> omega
    have hsum : xs.length = xs.count (base + (n : Int)) + rest.length := split_count xs
    rw [Nat.mul_succ]
    omega

/-- The unformalized P36 classification is needed only in this consequence.
The offset absorbs initial paint and the finite depth of returning excursions.
All four oriented axes have their own offset. -/
def MinAdmissions (s : State) (count : Nat) (depth : Int) : Prop :=
  ∀ a : Dir, ∃ m : Int, ∀ (t : Nat) (c : Int),
    m < c → c ≤ coord a (run s t).pos - depth → count ≤ (admissions a s t).count c

abbrev FourteenAtDeepCuts (s : State) := MinAdmissions s 14 61

/-- Turn a per-cut admission bound into the slope-1/54 affine position bound.
There is no assumption that a speed limit exists. -/
theorem affine_of_admissions_axis {s : State} {count : Nat} {depth : Int} (a : Dir)
    (m : Int) (hm : ∀ (t : Nat) (c : Int), m < c → c ≤ coord a (run s t).pos - depth →
      count ≤ (admissions a s t).count c) :
    ∃ C : Int, ∀ t : Nat, (4*(count:Int)-2) * coord a (run s t).pos ≤ (t:Int) + C := by
  refine ⟨4*((count:Int)*(m+depth)) - 2*coord a s.pos + 1, ?_⟩
  intro t
  let X := coord a (run s t).pos
  let N := (X-depth-m).toNat
  have he : count*N ≤ (admissions a s t).length := by
    apply count_interval count N (m+1)
    intro i hi
    apply hm
    · omega
    · dsimp [N, X] at hi; omega
  have hn : X - (m+depth) ≤ (N:Int) := by dsimp [N]; omega
  have hmN := Int.mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg count)
  have he' := Int.ofNat_le.mpr he
  rw [Int.natCast_mul] at he'
  rw [Int.mul_sub] at hmN
  have hb := credit_bound a s t
  unfold credit at hb
  change (4*(count:Int)-2)*X ≤ _
  change 2 * (2 * ((admissions a s t).length : Int) - X + _) ≤ _ at hb
  rw [Int.sub_mul, Int.mul_assoc]
  omega

theorem affine_of_admissions {s : State} {count : Nat} {depth : Int}
    (cuts : MinAdmissions s count depth) (a : Dir) :
    ∃ C : Int, ∀ t : Nat, (4*(count:Int)-2) * coord a (run s t).pos ≤ (t:Int) + C := by
  obtain ⟨m,hm⟩ := cuts a
  exact affine_of_admissions_axis a m hm

theorem affine_bound {s : State} (cuts : FourteenAtDeepCuts s) (a : Dir) :
    ∃ C : Int, ∀ t : Nat, 54 * coord a (run s t).pos ≤ (t : Int) + C :=
  affine_of_admissions cuts a

private theorem iterate_coord {s : State} {onset P : Nat} {v : Pos}
    (h : Translates s onset P v) (a : Dir) (k : Nat) :
    coord a (run s (onset+k*P)).pos = coord a (run s onset).pos + (k : Int) * coord a v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h.pos_shift, coord_add, ih]
    simp [Int.add_mul, Int.add_assoc]

/-- A translating ray satisfying an affine speed bound has the same bound on
its drift per period. The integration constant and transient disappear. -/
theorem slope_of_affine {s : State} {onset P : Nat} {v : Pos} (h : Translates s onset P v)
    (a : Dir) (D : Int) (hb : ∃ C : Int, ∀ t : Nat, D * coord a (run s t).pos ≤ (t : Int) + C) :
    D * coord a v ≤ (P : Int) := by
  obtain ⟨C, bound⟩ := hb
  apply Classical.byContradiction
  intro bad
  let B := (onset : Int) + C - D * coord a (run s onset).pos
  let k := B.toNat + 1
  have hk : (k : Int) > B := by dsimp [k]; omega
  have h0 : (0:Int) ≤ k := by omega
  have hg : (k : Int) * 1 ≤ (k : Int) * (D * coord a v - (P : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) h0
  have he := bound (onset + k*P)
  have heq : ((onset + k*P : Nat) : Int) = (onset : Int) + (k : Int) * (P : Int) := by
    exact (Int.natCast_add ..).trans (congrArg _ (Int.natCast_mul ..))
  rw [iterate_coord h a k, Int.mul_add, heq] at he
  rw [Int.mul_sub, Int.mul_one] at hg
  rw [← Int.mul_assoc, Int.mul_comm (k : Int) D, Int.mul_assoc] at hg
  dsimp [B] at hk
  omega

theorem slope_of_fourteen {s : State} {onset P : Nat} {v : Pos}
    (h : Translates s onset P v) (cuts : FourteenAtDeepCuts s) (a : Dir) :
    54 * coord a v ≤ (P : Int) :=
  slope_of_affine h a 54 (affine_bound cuts a)

end Crossing
end Highway
