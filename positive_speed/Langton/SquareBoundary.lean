import Langton.SquareSeam

/-!
# The two outermost seams

The particle-count argument behind the boundary bounces in Etse,
*How Long Can the Escaping Ant Be Confined?*, §4.2, adapted to count
all internal crossings next to either outer column of a square. The
initial position, heading and paint are unrestricted. The estimate
allows an incomplete excursion at both ends.
-/
namespace Langton.SquareSeam.Boundary
open Finset BoardUpper

/-- Select the left or right boundary column. -/
def wall (N : ℕ) (l : Bool) : ℤ := if l then 0 else (N:ℤ)-1

def indexOf (N : ℕ) (l : Bool) : ℕ := if l then 0 else N-2

private def level (N : ℕ) (y : ℤ) := 2*y+1-N

/-- Signed height of a black site. The sign accounts for which heading
axis is possible there in the initial checkerboard phase. -/
private def ink (l h b : Bool) (v : ℤ) : ℤ := if b then (if l = h then -v else v) else 0

private def paint (N : ℕ) (l : Bool) (s : State) : ℤ :=
  ∑ j ∈ range N, ink l (decide (checker N false s = (wall N l + 4 - j) % 2))
    (s.board (wall N l,j)) (level N j)

private def head (N : ℕ) (l : Bool) (s : State) : ℤ :=
  if s.pos.1 = wall N l then
    match s.dir with
    | .north => level N s.pos.2 - 1
    | .south => -level N s.pos.2 - 1
    | _ => 1
  else 0

private def score (N : ℕ) (l : Bool) (s : State) := paint N l s + head N l s

/-- A horizontal arrival from outside the board can occur only initially. -/
private def legal (N : ℕ) (l : Bool) (s : State) :=
  s.pos.1 = wall N l → s.dir ≠ (if l then Dir.east else Dir.west)

private theorem step_legal {N : ℕ} (l : Bool) (s : State) (inside : InBoard N N s.pos) :
    legal N l (step s) := by
  intro matchWall outward
  have pos : (step s).pos = s.pos + vec (step s).dir := rfl
  rw [pos,outward] at matchWall
  unfold InBoard at inside
  cases l <;> simp [wall,vec] at matchWall <;> omega

private theorem field_step {N : ℕ} (l : Bool) (s : State) (inside : InBoard N N s.pos) :
    paint N l (step s) - paint N l s =
      if s.pos.1 = wall N l then
        ink l (horizontal s.dir) (!(s.board s.pos)) (level N s.pos.2) -
        ink l (horizontal s.dir) (s.board s.pos) (level N s.pos.2)
      else 0 := by
  unfold paint
  rw [checker_step, ← sum_sub_distrib]
  have mem : s.pos.2.toNat ∈ range N := by
    unfold InBoard at inside
    rw [mem_range]
    omega
  rw [sum_eq_single_of_mem s.pos.2.toNat mem]
  · rw [Int.toNat_of_nonneg inside.2.2.1]
    by_cases touch : s.pos.1 = wall N l
    · have this : (wall N l,s.pos.2) = s.pos := by rw [← touch]
      have axis : decide (checker N false s = (wall N l + 4 - s.pos.2) % 2)
          = horizontal s.dir := by
        unfold checker
        cases h : horizontal s.dir <;>
          simp [BoardUpper.project, height,h,touch] <;> omega
      rw [axis,this,if_pos touch]
      simp [step]
    · have this : (wall N l,s.pos.2) ≠ s.pos := by
        intro eq
        exact touch (congrArg Prod.fst eq).symm
      simp only [step,if_neg this,if_neg touch,sub_self]
  · intro j _ hj
    have this : (wall N l,(j:ℤ)) ≠ s.pos := by
      intro eq
      have z : (j:ℤ) = s.pos.2 := congrArg Prod.snd eq
      omega
    simp only [step,if_neg this,sub_self]

private theorem gain {N : ℕ} (l : Bool) (s : State) (inside : InBoard N N s.pos)
    (after : InBoard N N (step s).pos) (ok : legal N l s) :
    (if (s.pos.1 = wall N l ↔ (step s).pos.1 = wall N l) then 0 else 1 : ℤ) ≤
    score N l (step s) - score N l s := by
  unfold score
  rw [add_sub_add_comm,field_step l s inside]
  unfold legal at ok
  have eq : (step s).pos = s.pos + vec (step s).dir := rfl
  rw [eq] at after
  unfold InBoard at inside after
  unfold head
  rw [eq]
  have dir : (step s).dir = turn (s.board s.pos) s.dir := rfl
  cases l <;> cases hd : s.dir <;> cases hb : s.board s.pos <;>
    simp [dir,hd,hb,wall,horizontal,ink,level,vec,turn,left,right] at ok after ⊢ <;>
    split_ifs <;> omega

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

private theorem field_bound (N : ℕ) (l : Bool) (s : State) (i j : ℕ) :
    paint N l (run s i) - paint N l (run s j) ≤ 2 * ((N*N/4:ℕ):ℤ) := by
  rw [← heights]
  unfold paint
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  rw [checker_run,checker_run]
  unfold ink
  split_ifs <;> simp [neg_le_abs,le_abs_self]


private def count (N : ℕ) (l : Bool) (s : State) (q : ℕ) : ℤ :=
  tally (fun j => (run s j).pos.1) ((indexOf N l:ℤ)+1) q

private theorem count_step {N : ℕ} (hN : 2 ≤ N) (l : Bool) (s : State) (q : ℕ)
    (h : InBoard N N (run s q).pos) (h' : InBoard N N (run s (q+1)).pos) :
    count N l s (q+1) = count N l s q +
      if ((run s q).pos.1 = wall N l ↔ (run s (q+1)).pos.1 = wall N l) then 0 else 1 := by
  unfold InBoard at h h'
  unfold count
  rw [tally,Nat.cast_add]
  cases l <;> simp only [wall,indexOf,↓reduceIte,Bool.false_eq_true] <;>
    split_ifs <;> omega

/-- The first crossing costs at most one and begins a segment whose first
endpoint is away from the wall. All subsequent gains telescope. -/
private theorem segment {N : ℕ} (hN : 2 ≤ N) (l : Bool) (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos)
    (started : count N l s q ≠ 0 ∨ (run s q).pos.1 ≠ wall N l) :
    ∃ i, count N l s q ≤ score N l (run s q) - paint N l (run s i) + 1 := by
  induction q with
  | zero =>
    change (0:ℤ) ≠ 0 ∨ s.pos.1 ≠ wall N l at started
    refine ⟨0,?_⟩
    simp [score,head,count,tally,run,started.resolve_left (by simp)]
  | succ q ih =>
    have h := stay q (by omega)
    have h' := stay (q+1) le_rfl
    have e := count_step hN l s q h h'
    by_cases live : count N l s q ≠ 0 ∨ (run s q).pos.1 ≠ wall N l
    · obtain ⟨i,hi⟩ := ih (fun k hk => stay k (by omega)) live
      refine ⟨i,?_⟩
      have ok : legal N l (run s q) := by
        cases q with
        | zero =>
          change (0:ℤ) ≠ 0 ∨ s.pos.1 ≠ wall N l at live
          exact fun hw => False.elim ((live.resolve_left (by simp)) hw)
        | succ q => exact step_legal l _ (stay q (by omega))
      have g := gain l (run s q) h h' ok
      rw [run] at e ⊢
      omega
    · push_neg at live
      have away : (run s (q+1)).pos.1 ≠ wall N l := by
        intro hw
        rw [if_pos (iff_of_true live.2 hw)] at e
        exact (started.resolve_left (by omega)) hw
      refine ⟨q+1,?_⟩
      simp only [score,head,if_neg away]
      split at e <;> omega

private theorem count_bound {N : ℕ} (hN : 2 ≤ N) (l : Bool) (s : State) (q : ℕ)
    (stay : ∀ j ≤ q, InBoard N N (run s j).pos) :
    count N l s q ≤ 2 * ((N*N/4:ℕ):ℤ) + 2 := by
  induction q with
  | zero => simp [count,tally]; positivity
  | succ q ih =>
    have earlier : ∀ k ≤ q, InBoard N N (run s k).pos := fun k hk => stay k (by omega)
    specialize ih earlier
    have e := count_step hN l s q (earlier q le_rfl) (stay _ le_rfl)
    by_cases current : (run s (q+1)).pos.1 = wall N l
    · by_cases prev : (run s q).pos.1 = wall N l
      · rw [if_pos (iff_of_true prev current)] at e
        omega
      · obtain ⟨i,hi⟩ := segment hN l s q earlier (.inr prev)
        simp only [score,head,if_neg prev] at hi
        have := field_bound N l s q i
        split at e <;> omega
    · obtain ⟨i,hi⟩ := segment hN l s (q+1) stay (.inr current)
      simp only [score,head,if_neg current] at hi
      have := field_bound N l s (q+1) i
      omega

/-- Each outermost seam has at most two crossings for every possible
boundary bounce, plus two end effects. This only treats the first seam
in from the chosen wall. -/
theorem outer_seam {N t : ℕ} (hN : 2 ≤ N) (s : State) (ht : FirstExit N N s t) (l : Bool) :
    crossings s t (indexOf N l) ≤ 2*(N*N/4) + 2 := by
  cases t with
  | zero => simp [crossings,tally]
  | succ q =>
    have ub := count_bound hN l s q (fun j hj => by
      by_contra ho
      exact (not_le.mpr (Nat.lt_succ_of_le hj)) (ht.2 ho))
    change (crossings s (q+1) (indexOf N l):ℤ) ≤ 2 * ((N*N/4:ℕ):ℤ) + 2 at ub
    omega

end Langton.SquareSeam.Boundary

namespace Langton
open SquareSeam Filter Asymptotics

/-- The two near-wall seams already have the right order. Thus only
indices strictly between them require a further uniform estimate. -/
theorem square_cubic_of_interior_seams
    (h : ∃ C : ℕ, ∀ (N : ℕ) (s : State) (t : ℕ), StartsIn N N s → FirstExit N N s t →
      ∀ i : ℕ, 0 < i → i < N-2 → crossings s t i ≤ C*N^2) :
    (fun N : ℕ => (unrestrictedSquareExit N : ℝ)) =Θ[atTop] (fun N : ℕ => (N:ℝ)^3) := by
  obtain ⟨C,h⟩ := h
  refine square_cubic_of_seams ⟨max 1 C,?_⟩
  intro N s t hs ht i hi
  have nh : 2 ≤ N := by omega
  by_cases outer : i = 0 ∨ i = N-2
  · have bound : crossings s t i ≤ 2*(N*N/4)+2 := by
      rcases outer with rfl | rfl
      · exact Boundary.outer_seam nh s ht true
      · exact Boundary.outer_seam nh s ht false
    have sq4 : 4 ≤ N^2 := Nat.pow_le_pow_left nh 2
    have cmp : N^2 ≤ max 1 C * N^2 := by simpa using Nat.mul_le_mul_right (N^2) (le_max_left 1 C)
    rw [sq] at sq4 cmp ⊢
    omega
  · exact (h N s t hs ht i (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (le_max_right 1 C))

end Langton
