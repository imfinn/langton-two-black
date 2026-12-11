import Langton.DiagonalTurn

/-!
Decoding signed diagonal steps relative to the two possible initial
heading axes. At successive visits to any one site the sign comparison
of adjacent directions alternates, since one and only one flip happened.
-/

namespace Langton.Diagonal

def letters (a b : ℤ) (s : State) : ℕ → List Bool
  | 0 => []
  | n+1 => up a b s.dir :: letters a b (step s) n


/-- Coordinates before a move, with the coordinate of that move first.
Swap them for the next move because horizontal and vertical steps alternate. -/
private def scan (t : Bool) (x y : ℤ) : List Bool → Bool
  | u :: v :: tail =>
    let x' := x + if u then 1 else -1
    if x' = 0 ∧ y = 0 then tail.isEmpty && ((u == v) == t)
    else scan t y x' (v :: tail)
  | _ => false

/-- A first return made on the penultimate arrival, at which the
incoming/outgoing sign comparison agrees with the initial one. -/
def illegal : List Bool → Bool
  | u :: v :: tail => scan (u == v) 0 0 (v :: tail)
  | _ => false
variable {a b : ℤ}

private def hor : Dir → Bool
  | .east | .west => true
  | .north | .south => false

private theorem hor_turn (b : Bool) (d : Dir) :
    hor (turn b d) = !hor d := by
  cases b <;> cases d <;> rfl

private theorem hor_dir (s : State) (n : ℕ) :
    hor (run s n).dir = if n % 2 = 0 then hor s.dir else !hor s.dir := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next_dir, hor_turn, ih]
    split_ifs <;> first | omega | simp

private def coords (a b : ℤ) (d : Dir) (p : Point) : Point :=
  if hor d then (b * p.2, a * p.1) else (a * p.1, b * p.2)

private theorem coords_add (a b : ℤ) (d : Dir) (p q : Point) :
    coords a b d (p + q) = coords a b d p + coords a b d q := by
  unfold coords
  split <;> simp [mul_add]

private theorem coords_zero (hs : Sign a b) (d : Dir) (p : Point) :
    coords a b d p = 0 ↔ p = 0 := by
  obtain ⟨x,y⟩ := p
  unfold coords
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> split <;> simp [Prod.mk_eq_zero, and_comm]

private theorem time_even (s : State) (n : ℕ) (he : (run s n).pos = s.pos) : n % 2 = 0 := by
  suffices ((run s n).pos.1 + (run s n).pos.2) % 2 =
      (s.pos.1 + s.pos.2 + (n:ℤ)) % 2 by
    rw [he] at this
    omega
  clear he
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [show (run s (n+1)).pos = (run s n).pos + vec (run s (n+1)).dir from rfl]
    cases (run s (n+1)).dir <;> simp only [Prod.fst_add,Prod.snd_add,vec] <;> omega

private theorem tilt_flip (hs : Sign a b) :
    ∀ (d e : Dir) (c : Bool), hor d = hor e →
      (up a b d == up a b (turn c d)) ≠ (up a b e == up a b (turn (!c) e)) := by
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> decide +kernel

private theorem next_hit_ink (s : State) (n : ℕ) (h : 0 < n)
    (hn : (run s n).pos = s.pos)
    (havoid : ∀ i, 0 < i → i < n → (run s i).pos ≠ s.pos) :
    read s n = !read s 0 := by
  have z : relPos s 0 = 0 := by simp [relPos, run]
  rw [read_eq_relInk, show relPos s n = 0 by simp [relPos, hn],
    read_eq_relInk, z]
  clear hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [relInk_succ]
    by_cases h' : n = 0
    · subst n; rw [z,if_pos rfl]
    · have hne : relPos s n ≠ 0 := sub_ne_zero.mpr (havoid n (by omega) (by omega))
      rw [if_neg (Ne.symm hne)]
      exact ih (by omega) (fun i hi hu => havoid i hi (by omega))

theorem next_hit_tilt (hs : Sign a b) (s : State) (n : ℕ) (h : 0 < n)
    (hn : (run s n).pos = s.pos)
    (havoid : ∀ i, 0 < i → i < n → (run s i).pos ≠ s.pos) :
    (up a b s.dir == up a b (run s 1).dir) ≠
      (up a b (run s n).dir == up a b (run s (n+1)).dir) := by
  rw [next_dir, next_dir s n, next_hit_ink s n h hn havoid]
  exact tilt_flip hs _ _ _ (by rw [hor_dir s n, if_pos (time_even s n hn)])

private theorem coords_turn (a b : ℤ) (d : Dir) (c : Bool) (p : Point) :
    coords a b (turn c d) p = (coords a b d p).swap := by
  unfold coords
  rw [hor_turn]
  cases hor d <;> rfl

private theorem coords_vec (hs : Sign a b) :
    ∀ d, coords a b d (vec d) = (0, if up a b d then 1 else -1) := by
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> decide +kernel

private theorem coords_next (hs : Sign a b) (s : State) (i : ℕ) (x y : ℤ)
    (h : coords a b (run s i).dir (relPos s i) = (x,y)) :
    coords a b (run s (i+1)).dir (relPos s (i+1)) =
      (y, x + if up a b (run s (i+1)).dir then 1 else -1) := by
  rw [next_relPos, next_dir, coords_add, coords_vec hs, coords_turn, h]
  simp

private theorem letters_pair (a b : ℤ) (s : State) (i n : ℕ) :
    letters a b (run s (i+1)) (n+2) =
      up a b (run s (i+1)).dir :: up a b (run s (i+2)).dir ::
      letters a b (run s (i+3)) n := rfl

private theorem scan_run (hs : Sign a b) (s : State) (n i : ℕ) (x y : ℤ)
    (h : coords a b (run s i).dir (relPos s i) = (x,y))
    (away : ∀ j, 0 < j → j ≤ i → (run s j).pos ≠ s.pos) :
    scan (up a b s.dir == up a b (run s 1).dir) x y
      (letters a b (run s (i+1)) (n+2)) = false := by
  induction n generalizing i x y with
  | _ =>
    have hc := coords_next hs s i x y h
    rw [letters_pair,scan]
    by_cases hit : (x + if up a b (run s (i+1)).dir then 1 else -1) = 0 ∧ y = 0
    · rw [if_pos hit]
      have hr : (run s (i+1)).pos = s.pos := by
        apply sub_eq_zero.mp
        apply (coords_zero hs (run s (i+1)).dir _).mp
        change coords a b (run s (i+1)).dir (relPos s (i+1)) = _
        rw [hc, hit.1, hit.2]; rfl
      have neq := next_hit_tilt hs s (i+1) (by omega) hr
        (fun j hj hj' => away j hj (by omega))
      rw [beq_eq_false_iff_ne.mpr (Ne.symm neq), Bool.and_false]
    · rw [if_neg hit]
      have hr : (run s (i+1)).pos ≠ s.pos := by
        intro eq
        have z : relPos s (i+1) = 0 := sub_eq_zero.mpr eq
        have := (coords_zero hs (run s (i+1)).dir _).mpr z
        rw [hc] at this
        exact hit ⟨congrArg Prod.snd this, congrArg Prod.fst this⟩
      first
      | rfl
      | rename_i ih
        exact ih (i+1) _ _ hc (fun j hj hj' => by
          rcases lt_or_eq_of_le hj' with h|rfl
          · exact away j hj (by omega)
          · exact hr)

theorem letters_legal (hs : Sign a b) (s : State) (n : ℕ) :
    illegal (letters a b s n) = false := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 => exact scan_run hs s n 0 0 0 (by simp [coords, relPos, run]) (by omega)

end Langton.Diagonal
