import Langton.Escape

/-! A finite seed can cause quadratically long confinement in a square.
In coordinates (u,v) = ((x+y)/2,(x-y)/2) at even times, the path snakes
through rows v = 0, 2, 4, ... with two connecting moves between rows. -/

namespace Langton

private def lane (m k : ℕ) : ℕ := k / (m+2)
private def slot (m k : ℕ) : ℕ := k % (m+2)

private theorem slot_lt (m k : ℕ) : slot m k < m+2 :=
  Nat.mod_lt _ (by omega)

private def gridU (m k : ℕ) : ℕ :=
  if lane m k % 2 = 0 then min (slot m k) m else m - min (slot m k) m

private def gridV (m k : ℕ) : ℕ :=
  2 * lane m k + if slot m k = m+1 then 1 else 0

private def dx (m k : ℕ) : ℤ :=
  if lane m k % 2 = 0 ∨ m ≤ slot m k then 1 else -1

private def dy (m k : ℕ) : ℤ :=
  if slot m k < m then dx m k else -1

private theorem dx_values (m k : ℕ) : dx m k = 1 ∨ dx m k = -1 := by
  unfold dx
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem gridU_le (m k : ℕ) : gridU m k ≤ m := by
  unfold gridU
  split
  · exact min_le_right ..
  · exact Nat.sub_le ..

private theorem grid_injective (m : ℕ) {p q : ℕ} (hu : gridU m p = gridU m q)
    (hv : gridV m p = gridV m q) : p = q := by
  have hp := slot_lt m p
  have hq := slot_lt m q
  unfold gridV at hv
  have sameLane : lane m p = lane m q := by split_ifs at hv <;> omega
  rw [sameLane] at hv
  unfold gridU at hu
  rw [sameLane] at hu
  have sameSlot : slot m p = slot m q := by
    simp only [min_def] at hu
    split_ifs at hv hu <;> omega
  calc
    p = (m+2) * lane m p + slot m p := (Nat.div_add_mod p (m+2)).symm
    _ = (m+2) * lane m q + slot m q := by rw [sameLane, sameSlot]
    _ = q := Nat.div_add_mod q (m+2)

private theorem no_shared_intermediate (m p q : ℕ) (hneg : dx m q = -1)
    (hu : gridU m q = gridU m p + 1) (hv : gridV m q = gridV m p + 1) : False := by
  have hdir : lane m q % 2 ≠ 0 ∧ slot m q < m := by
    unfold dx at hneg
    split at hneg <;> omega
  unfold gridV at hv
  rw [if_neg (show slot m q ≠ m+1 by omega)] at hv
  have hend : slot m p = m+1 := by split_ifs at hv <;> omega
  rw [if_pos hend] at hv
  have heven : lane m p % 2 = 0 := by omega
  have hp : gridU m p = m := by simp [gridU, heven, hend]
  have hq := gridU_le m q
  omega

private def snake (m n : ℕ) : Point :=
  let k := n / 2
  ((gridU m k : ℤ) + (gridV m k : ℤ) + (if n % 2 = 0 then 0 else dx m k),
    (gridU m k : ℤ) - (gridV m k : ℤ))

private theorem snake_parity (m n : ℕ) :
    ((snake m n).1 + (snake m n).2) % 2 = (n % 2 : ℕ) := by
  have h := dx_values m (n / 2)
  unfold snake
  dsimp only
  by_cases he : n % 2 = 0
  · simp only [if_pos he]
    omega
  · simp only [if_neg he]
    rcases h with h | h <;> omega

private theorem snake_injective (m : ℕ) : Function.Injective (snake m) := by
  intro n t h
  have parityEq : n % 2 = t % 2 := by
    have eq := congrArg (fun p : Point => (p.1 + p.2) % 2) h
    dsimp only at eq
    rw [snake_parity, snake_parity] at eq
    exact_mod_cast eq
  have finish (h : n / 2 = t / 2) : n = t := by omega
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (gridU m (n/2) : ℤ) + (gridV m (n/2) : ℤ) + _ =
    (gridU m (t/2) : ℤ) + (gridV m (t/2) : ℤ) + _ at hx
  change (gridU m (n/2) : ℤ) - (gridV m (n/2) : ℤ) =
    (gridU m (t/2) : ℤ) - (gridV m (t/2) : ℤ) at hy
  apply finish
  by_cases he : n % 2 = 0
  · have ht : t % 2 = 0 := parityEq.symm.trans he
    simp only [if_pos he, if_pos ht] at hx
    exact grid_injective m (by omega) (by omega)
  · have ht : t % 2 ≠ 0 := by omega
    simp only [if_neg he, if_neg ht] at hx
    rcases dx_values m (n/2) with hn | hn <;> rcases dx_values m (t/2) with ht | ht
    · exact grid_injective m (by omega) (by omega)
    · exact (no_shared_intermediate m (n/2) (t/2) ht (by omega) (by omega)).elim
    · exact (no_shared_intermediate m (t/2) (n/2) hn (by omega) (by omega)).elim
    · exact grid_injective m (by omega) (by omega)

private theorem next_slot (m k : ℕ) :
    (lane m (k+1) = lane m k ∧ slot m (k+1) = slot m k + 1 ∧ slot m k < m+1) ∨
    (lane m (k+1) = lane m k + 1 ∧ slot m (k+1) = 0 ∧ slot m k = m+1) := by
  have repr : k+1 = (m+2) * lane m k + (slot m k + 1) := by
    have h : (m+2) * lane m k + slot m k = k := Nat.div_add_mod k (m+2)
    omega
  have hLane : lane m (k+1) = lane m k + (slot m k + 1) / (m+2) := by
    change (k+1) / (m+2) = _
    rw [repr, Nat.mul_add_div (by omega)]
  have hSlot : slot m (k+1) = (slot m k + 1) % (m+2) := by
    change (k+1) % (m+2) = _
    rw [repr, Nat.mul_add_mod]
  have h := slot_lt m k
  by_cases hm : slot m k < m+1
  · rw [Nat.div_eq_of_lt (by omega)] at hLane
    rw [Nat.mod_eq_of_lt (by omega)] at hSlot
    exact Or.inl ⟨by omega, hSlot, hm⟩
  · have hend : slot m k + 1 = m+2 := by omega
    simp only [hend, Nat.div_self (by omega : 0 < m+2)] at hLane
    simp only [hend, Nat.mod_self] at hSlot
    exact Or.inr ⟨hLane, hSlot, by omega⟩

private theorem grid_step (m k : ℕ) :
    (gridU m (k+1) : ℤ) + (gridV m (k+1) : ℤ) =
      (gridU m k : ℤ) + (gridV m k : ℤ) + dx m k ∧
    (gridU m (k+1) : ℤ) - (gridV m (k+1) : ℤ) =
      (gridU m k : ℤ) - (gridV m k : ℤ) + dy m k := by
  rcases next_slot m k with ⟨hLane, hSlot, hi⟩ | ⟨hLane, hSlot, hi⟩
  · simp only [gridU, gridV, dx, dy, hLane, hSlot, min_def]
    split_ifs <;> omega
  · by_cases he : lane m k % 2 = 0
    · have ho : (lane m k + 1) % 2 ≠ 0 := by omega
      simp [gridU, gridV, dx, dy, hLane, hSlot, hi, he, ho, min_def]
      omega
    · have ho : (lane m k + 1) % 2 = 0 := by omega
      simp [gridU, gridV, dx, dy, hLane, hSlot, hi, he, ho, min_def]
      omega

private def snakeDir (m n : ℕ) : Dir :=
  if n % 2 = 0 then (if dx m (n/2) = 1 then .east else .west)
  else if dy m (n/2) = 1 then .north else .south

private theorem snake_step (m n : ℕ) :
    snake m (n+1) = snake m n + vec (snakeDir m n) := by
  have dxs := dx_values m (n/2)
  by_cases h : n % 2 = 0
  · have hq : (n+1)/2 = n/2 := by omega
    have hn : (n+1)%2 ≠ 0 := by omega
    rcases dxs with e | e <;> simp [snake, snakeDir, vec, h, hn, hq, e]
  · have hq : (n+1)/2 = n/2+1 := by omega
    have hn : (n+1)%2 = 0 := by omega
    obtain ⟨hx, hy⟩ := grid_step m (n/2)
    have dyVal : dy m (n/2) = 1 ∨ dy m (n/2) = -1 := by
      unfold dy
      split
      · exact dxs
      · exact Or.inr rfl
    rcases dyVal with e | e <;> simp [snake, snakeDir, vec, h, hn, hq, e, hx, hy]

private def incoming (m : ℕ) : ℕ → Dir
  | 0 => .north
  | n+1 => snakeDir m n

private theorem snake_turn (m n : ℕ) :
    turn (decide (snakeDir m n = left (incoming m n))) (incoming m n) =
      snakeDir m n := by
  cases n with
  | zero =>
    simp only [incoming, snakeDir, Nat.zero_mod, if_true]
    split_ifs <;> decide
  | succ n =>
    by_cases h : n % 2 = 0
    · have hn : (n+1) % 2 ≠ 0 := by omega
      simp only [incoming, snakeDir, if_pos h, if_neg hn]
      split_ifs <;> decide
    · have hn : (n+1) % 2 = 0 := by omega
      simp only [incoming, snakeDir, if_neg h, if_pos hn]
      split_ifs <;> decide

/-- Put a black cell at each prescribed left turn in the finite prefix. -/
private def snakeSeed (m T : ℕ) : State where
  board z := decide (∃ j : Fin T, snake m j.val = z ∧ snakeDir m j.val = left (incoming m j.val))
  pos := snake m 0
  dir := .north

private theorem snakeSeed_finite (m T : ℕ) : FiniteInk (snakeSeed m T) := by
  apply ((Finset.range T).image (snake m)).finite_toSet.subset
  intro z hz
  change decide (∃ j : Fin T, snake m j.val = z ∧
    snakeDir m j.val = left (incoming m j.val)) = true at hz
  obtain ⟨j, h, _⟩ := of_decide_eq_true hz
  exact Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, h⟩

private theorem snakeSeed_read (m T n : ℕ) (hn : n < T) :
    (snakeSeed m T).board (snake m n) = decide (snakeDir m n = left (incoming m n)) := by
  simp only [snakeSeed, decide_eq_decide]
  constructor
  · rintro ⟨j, hj, hleft⟩
    rwa [snake_injective m hj] at hleft
  · exact fun hleft => ⟨⟨n, hn⟩, rfl, hleft⟩

/-- The colour at a cell stays unchanged until the first visit. -/
theorem unvisited_colour (c : State) (z : Point) (n : ℕ)
    (h : ∀ j < n, (run c j).pos ≠ z) : (run c n).board z = c.board z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun j hj => h j (by omega))
    have away := (h n (by omega)).symm
    simpa [run, step, away] using old

private theorem snake_replay (m T : ℕ) :
    ∀ n ≤ T, (run (snakeSeed m T) n).pos = snake m n ∧
      (run (snakeSeed m T) n).dir = incoming m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      let c := snakeSeed m T
      have curr := ih n (by omega) (by omega)
      have clean : (run c n).board (snake m n) = c.board (snake m n) := by
        apply unvisited_colour
        intro i hi eq
        have old := (ih i (by omega) (by omega)).1
        have same := snake_injective m (old.symm.trans eq)
        omega
      have dir : (step (run c n)).dir = snakeDir m n := by
        change turn ((run c n).board (run c n).pos) (run c n).dir = snakeDir m n
        rw [curr.1, curr.2, clean, snakeSeed_read m T n (by omega)]
        exact snake_turn m n
      refine ⟨?_, dir⟩
      change (run c n).pos + vec (step (run c n)).dir = snake m (n+1)
      rw [curr.1, dir, snake_step]

private theorem snake_zero (m : ℕ) : snake m 0 = 0 := by
  simp [snake, gridU, gridV, lane, slot]

private theorem snake_in_square (m n : ℕ) (hn : n < 2 * ((m+1)*(m+2))) (a : Dir) :
    project a (snake m n) ≤ ((3*m+2 : ℕ) : ℤ) := by
  have hLane : lane m (n/2) < m+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m+2)).mpr
    omega
  have hu := gridU_le m (n/2)
  have hv : gridV m (n/2) ≤ 2*m+1 := by unfold gridV; split <;> omega
  have hx : -1 ≤ (if n % 2 = 0 then 0 else dx m (n/2)) ∧
      (if n % 2 = 0 then 0 else dx m (n/2)) ≤ 1 := by
    rcases dx_values m (n/2) with h | h <;> simp only [h] <;> split <;> omega
  cases a <;> simp [project, snake] <;> omega

/-- Some finite seed remains in the square of radius 3m+2 through all times
strictly below 2(m+1)(m+2). -/
theorem quadratic_confinement (m : ℕ) :
    ∃ c : State, FiniteInk c ∧ ∀ n < 2 * ((m+1)*(m+2)), escapeRadius c n ≤ 3*m+2 := by
  let T := 2 * ((m+1)*(m+2))
  let c := snakeSeed m T
  refine ⟨c, snakeSeed_finite m T, ?_⟩
  intro n hn
  obtain ⟨a, ha⟩ := exists_project_relPos_eq_escapeRadius c n
  have hp := (snake_replay m T n hn.le).1
  have zero : c.pos = 0 := snake_zero m
  rw [relPos, hp, zero, sub_zero] at ha
  exact_mod_cast ha ▸ snake_in_square m n hn a

/-- There is no linear square-exit estimate with both coefficient and
starting radius uniform over finite seeds. -/
theorem no_uniform_linear_square_exit (A R₀ : ℕ) :
    ∃ c : State, ∃ r ≥ R₀, FiniteInk c ∧ ∀ n ≤ A*r, escapeRadius c n ≤ r := by
  let m := 2*A+R₀
  obtain ⟨c, hfin, confined⟩ := quadratic_confinement m
  refine ⟨c, 3*m+2, by dsimp [m]; omega, hfin, ?_⟩
  intro n hn
  have hscale : (2*A)*(3*m+2) ≤ m*(3*m+2) :=
    Nat.mul_le_mul_right _ (by dsimp [m]; omega)
  apply confined
  have htime : A*(3*m+2) < 2*((m+1)*(m+2)) := by
    nlinarith only [hscale, Nat.zero_le m, Nat.zero_le (m*m)]
  exact hn.trans_lt htime

end Langton
