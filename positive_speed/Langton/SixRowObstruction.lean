import Mathlib

/-!
# Obstruction to additive row certificates in height six

Consider the abstract one-column test with six ports. The ant enters
eastward at x, turns to one adjacent row z, flips both cells, and either
leaves westward or requests a child excursion on the right. The caller
may answer such a child at any port of opposite parity. Column masks
have their lowest bit on row zero and rows increase southward.

A cost on a single entry/return pair and a column potential depending
only on entry parity and current mask cannot satisfy the usual local
inequality with strictly positive costs. This is an obstruction to
a particular relaxation. It does not assert that the sixteen local
histories below can be simultaneously realized by any actual board.
-/
namespace Langton.SixRow

abbrev Calls := List (ℕ × ℕ)

/-- The y coordinate increases downwards. White sends an eastbound
ant down, a westbound ant up. Ordinary turns are used at both cells.
An eastward departure must be followed by the specified child call. -/
def check (y n : ℕ) : Calls → ℕ → ℕ → Bool → Bool
  | w, m, x, east =>
    let down := east != m.testBit x
    let z := if down then x+1 else x-1
    let out := down == m.testBit z
    let a := m ^^^ (2^x + 2^z)
    decide (x < 6 ∧ z < 6 ∧ z ≠ x) &&
    match w with
    | [] => !out && z == y && a == n
    | (u,v) :: s => out && z == u && decide (u%2 ≠ v%2) && check y n s a v false

def costSum (c : ℕ → ℕ → ℝ) : Calls → ℝ
  | [] => 0
  | (x,y)::w => c x y + costSum c w

def Law (c P : ℕ → ℕ → ℝ) : Prop :=
  ∀ (m n x y : ℕ) (w : Calls), m < 64 → check y n w m x true →
    c x y - costSum c w ≤ P (x%2) n - P (x%2) m

/-- Each parity has balanced changes of mask. All child costs
cancel against principal costs except four copies of each of 23
and 32 on the principal side. -/
theorem obstruction (c P : ℕ → ℕ → ℝ) (law : Law c P) :
    c 2 3 + c 3 2 ≤ 0 := by
  have h0 := law 0 12 2 3 [] (by decide) (by decide +kernel)
  have h1 := law 0 24 3 4 [] (by decide) (by decide +kernel)
  have h2 := law 6 0 2 1 [] (by decide) (by decide +kernel)
  have h3 := law 12 18 2 3 [(1,4)] (by decide) (by decide +kernel)
  have h4 := law 12 0 3 2 [] (by decide) (by decide +kernel)
  have h5 := law 18 30 2 3 [] (by decide) (by decide +kernel)
  have h6 := law 18 12 3 2 [(4,1)] (by decide) (by decide +kernel)
  have h7 := law 24 30 1 2 [] (by decide) (by decide +kernel)
  have h8 := law 30 33 0 5 [(1,2),(3,4)] (by decide) (by decide +kernel)
  have h9 := law 30 45 1 4 [(0,5)] (by decide) (by decide +kernel)
  have h10 := law 30 18 3 2 [] (by decide) (by decide +kernel)
  have h11 := law 30 6 4 3 [] (by decide) (by decide +kernel)
  have h12 := law 33 45 2 3 [] (by decide) (by decide +kernel)
  have h13 := law 33 30 5 0 [(4,3),(2,1)] (by decide) (by decide +kernel)
  have h14 := law 45 33 3 2 [] (by decide) (by decide +kernel)
  have h15 := law 45 30 4 1 [(5,0)] (by decide) (by decide +kernel)
  norm_num only [costSum, Nat.reduceMod] at *
  linarith

theorem no_positive (c P : ℕ → ℕ → ℝ)
    (h₁ : 0 < c 2 3) (h₂ : 0 < c 3 2) : ¬ Law c P :=
  fun h => (not_lt_of_ge (obstruction c P h)) (add_pos h₁ h₂)


/- Give each call the preceding return port on the same seam as
extra memory. The state potential now remembers both ports, one
on either side of the column. The two most recent returns determine
the entry parity, so the potential may use that parity too. -/

def lastPort (prev : ℕ) : Calls → ℕ
  | [] => prev
  | (_,y)::w => lastPort y w

def memoryCost (c : ℕ → ℕ → ℕ → ℝ) (prev : ℕ) : Calls → ℝ
  | [] => 0
  | (x,y)::w => c prev x y + memoryCost c y w

def MemoryLaw (c P : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ (m n x y a b : ℕ) (w : Calls),
    (m < 64 ∧ a < 6 ∧ b < 6 ∧ a%2 ≠ x%2 ∧ b%2 = x%2) → check y n w m x true →
    c a x y - memoryCost c b w ≤ P n y (lastPort b w) - P m a b

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
/-- A balanced multiset of 80 calls, using 78 distinct transitions,
leaves sixteen copies each of two costs. -/
theorem memory_obstruction (c P : ℕ → ℕ → ℕ → ℝ) (law : MemoryLaw c P) :
    c 2 3 2 + c 3 2 3 ≤ 0 := by
  have t0 := law 0 12 2 3 3 4 [] (by decide) (by decide +kernel)
  have t1 := law 2 14 2 3 3 2 [] (by decide) (by decide +kernel)
  have t2 := law 3 27 3 4 4 3 [] (by decide) (by decide +kernel)
  have t3 := law 5 10 2 3 3 2 [(1,0),(1,2),(1,2)] (by decide) (by decide +kernel)
  have t4 := law 8 56 4 5 1 2 [] (by decide) (by decide +kernel)
  have t5 := law 9 57 4 5 1 2 [] (by decide) (by decide +kernel)
  have t6 := law 10 17 1 4 4 3 [(0,3)] (by decide) (by decide +kernel)
  have t7 := law 10 58 4 5 3 2 [] (by decide) (by decide +kernel)
  have t8 := law 12 15 0 1 1 2 [] (by decide) (by decide +kernel)
  have t9 := law 12 18 2 3 3 4 [(1,4)] (by decide) (by decide +kernel)
  have t10 := law 14 8 2 1 3 2 [] (by decide) (by decide +kernel)
  have t11 := law 15 9 2 1 1 2 [] (by decide) (by decide +kernel)
  have t12 := law 17 23 1 2 4 3 [] (by decide) (by decide +kernel)
  have t13 := law 18 33 1 4 2 3 [(0,5)] (by decide) (by decide +kernel)
  have t14 := law 18 30 2 3 3 4 [] (by decide) (by decide +kernel)
  have t15 := law 18 60 3 2 2 1 [(4,5),(4,1)] (by decide) (by decide +kernel)
  have t16 := law 18 12 4 1 1 0 [(3,2)] (by decide) (by decide +kernel)
  have t17 := law 21 26 2 3 3 4 [(1,0),(1,2),(1,2)] (by decide) (by decide +kernel)
  have t18 := law 21 41 3 2 2 1 [(4,5),(4,3),(4,3)] (by decide) (by decide +kernel)
  have t19 := law 23 43 3 2 2 3 [(4,5),(4,3),(4,3)] (by decide) (by decide +kernel)
  have t20 := law 24 30 1 2 0 3 [] (by decide) (by decide +kernel)
  have t21 := law 24 0 4 3 1 4 [] (by decide) (by decide +kernel)
  have t22 := law 26 21 3 2 2 3 [(2,1),(2,1),(0,1)] (by decide) (by decide +kernel)
  have t23 := law 26 2 4 3 3 2 [] (by decide) (by decide +kernel)
  have t24 := law 27 24 1 0 4 3 [] (by decide) (by decide +kernel)
  have t25 := law 29 5 4 3 1 2 [] (by decide) (by decide +kernel)
  have t26 := law 30 33 0 5 1 0 [(1,2),(3,4)] (by decide) (by decide +kernel)
  have t27 := law 30 33 0 5 3 4 [(1,2),(3,4)] (by decide) (by decide +kernel)
  have t28 := law 30 45 1 4 0 1 [(0,5)] (by decide) (by decide +kernel)
  have t29 := law 30 24 2 1 3 4 [] (by decide) (by decide +kernel)
  have t30 := law 30 18 3 2 0 1 [] (by decide) (by decide +kernel)
  have t31 := law 30 18 3 2 2 3 [] (by decide) (by decide +kernel)
  have t32 := law 32 38 1 2 2 1 [] (by decide) (by decide +kernel)
  have t33 := law 32 44 2 3 3 2 [] (by decide) (by decide +kernel)
  have t34 := law 32 56 3 4 2 1 [] (by decide) (by decide +kernel)
  have t35 := law 33 45 2 3 3 2 [] (by decide) (by decide +kernel)
  have t36 := law 33 45 2 3 5 4 [] (by decide) (by decide +kernel)
  have t37 := law 33 18 4 1 5 4 [(5,0)] (by decide) (by decide +kernel)
  have t38 := law 33 30 5 0 2 1 [(4,3),(2,1)] (by decide) (by decide +kernel)
  have t39 := law 33 30 5 0 4 5 [(4,3),(2,1)] (by decide) (by decide +kernel)
  have t40 := law 34 46 2 3 3 2 [] (by decide) (by decide +kernel)
  have t41 := law 34 58 3 4 2 3 [] (by decide) (by decide +kernel)
  have t42 := law 35 59 3 4 2 3 [] (by decide) (by decide +kernel)
  have t43 := law 38 41 0 3 3 4 [(1,2)] (by decide) (by decide +kernel)
  have t44 := law 38 26 5 2 2 1 [(4,3)] (by decide) (by decide +kernel)
  have t45 := law 40 43 0 1 1 2 [] (by decide) (by decide +kernel)
  have t46 := law 40 46 1 2 0 3 [] (by decide) (by decide +kernel)
  have t47 := law 41 47 1 2 2 3 [] (by decide) (by decide +kernel)
  have t48 := law 41 21 2 3 3 2 [(3,4),(3,4),(5,4)] (by decide) (by decide +kernel)
  have t49 := law 43 40 1 0 2 3 [] (by decide) (by decide +kernel)
  have t50 := law 43 29 4 1 1 2 [(5,2)] (by decide) (by decide +kernel)
  have t51 := law 44 50 2 3 3 2 [(1,4)] (by decide) (by decide +kernel)
  have t52 := law 44 32 3 2 2 1 [] (by decide) (by decide +kernel)
  have t53 := law 45 51 1 4 4 5 [(2,3)] (by decide) (by decide +kernel)
  have t54 := law 45 48 2 3 3 4 [(1,0),(1,4)] (by decide) (by decide +kernel)
  have t55 := law 45 33 3 2 2 1 [] (by decide) (by decide +kernel)
  have t56 := law 45 30 4 1 3 2 [(5,0)] (by decide) (by decide +kernel)
  have t57 := law 46 40 2 1 3 2 [] (by decide) (by decide +kernel)
  have t58 := law 46 34 3 2 2 3 [] (by decide) (by decide +kernel)
  have t59 := law 47 35 3 2 2 3 [] (by decide) (by decide +kernel)
  have t60 := law 48 60 2 3 3 4 [] (by decide) (by decide +kernel)
  have t61 := law 48 45 3 2 2 1 [(4,1),(0,1)] (by decide) (by decide +kernel)
  have t62 := law 50 62 2 3 3 4 [] (by decide) (by decide +kernel)
  have t63 := law 50 44 3 2 2 1 [(4,1)] (by decide) (by decide +kernel)
  have t64 := law 50 44 3 2 2 3 [(4,1)] (by decide) (by decide +kernel)
  have t65 := law 51 3 5 4 4 3 [] (by decide) (by decide +kernel)
  have t66 := law 56 62 1 2 0 3 [] (by decide) (by decide +kernel)
  have t67 := law 56 62 1 2 4 1 [] (by decide) (by decide +kernel)
  have t68 := law 56 32 4 3 5 2 [] (by decide) (by decide +kernel)
  have t69 := law 57 33 4 3 5 2 [] (by decide) (by decide +kernel)
  have t70 := law 58 34 4 3 5 2 [] (by decide) (by decide +kernel)
  have t71 := law 58 10 5 4 4 3 [] (by decide) (by decide +kernel)
  have t72 := law 59 56 1 0 4 3 [] (by decide) (by decide +kernel)
  have t73 := law 60 18 2 3 3 4 [(1,4),(5,4)] (by decide) (by decide +kernel)
  have t74 := law 60 48 3 2 2 1 [] (by decide) (by decide +kernel)
  have t75 := law 62 50 3 2 2 1 [] (by decide) (by decide +kernel)
  have t76 := law 62 50 3 2 2 3 [] (by decide) (by decide +kernel)
  have t77 := law 62 38 4 3 3 4 [] (by decide) (by decide +kernel)

  simp only [memoryCost,lastPort] at *
  linarith

theorem no_positive_memory (c P : ℕ → ℕ → ℕ → ℝ)
    (h₁ : 0 < c 2 3 2) (h₂ : 0 < c 3 2 3) : ¬ MemoryLaw c P :=
  fun h => (not_lt_of_ge (memory_obstruction c P h)) (add_pos h₁ h₂)

end Langton.SixRow
