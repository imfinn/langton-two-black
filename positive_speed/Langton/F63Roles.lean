import Langton.F63Extrema

/-! ## B91 §§2–3. A deterministic part of the argument after taking a limit

The integer role order, the common tilted normal, bounded strips for each
role, local finiteness, family priorities and the column contacts are inputs.
The proof below does not postulate a bound uniform over roles or cuts.
A call is an endpoint of its own version, in either order.
-/

namespace Langton.F63

structure Roles (α : Type*) (k : ℕ) extends Calls α where
  role : α → ℤ
  onto : Function.Surjective role
  prev_role : ∀ i, role (prev i) = role i
  next_role : ∀ i, role (next i) = role i
  paired : Function.Involutive mate
  a : ℤ
  b : ℤ
  ha : a ≠ 0
  hb : b ≠ 0
  strip : ∀ t : ℤ, ∃ B : ℕ, ∀ i, role i = t → (height a b (pos i)).natAbs ≤ B
  degree : ∀ t : ℤ, ∃ m : ℤ, ∀ i, role i = t → -m ≤ role (mate i) ∧ role (mate i) ≤ m
  rank : ℤ → ℤ → ℕ
  small : ∀ i, role i < role (mate i) → rank (role i) (role (mate i)) < k
  priority : ∀ i j, role i < role j → role j ≤ role (mate i) → role (mate i) < role (mate j) →
    rank (role i) (role (mate i)) < rank (role j) (role (mate j))

namespace Roles
variable {α : Type*} {k : ℕ} (g : Roles α k)

def z (i : α) := height g.a g.b (g.pos i)
def family (u v : ℤ) := u < v ∧ ∃ i, g.role i = u ∧ g.role (g.mate i) = v
def across (t : ℤ) (i : α) := g.role i ≤ t ∧ t < g.role (g.mate i)
def band (l r : ℤ) := {i | l ≤ g.role i ∧ g.role i ≤ r}

theorem closed (l r : ℤ) : g.toCalls.Closed (g.band l r) := by
  intro i hi
  simp only [band,Set.mem_setOf_eq,g.prev_role,g.next_role] at hi ⊢
  exact ⟨hi,hi⟩

theorem bounded (l r : ℤ) : ∃ B : ℕ, ∀ i ∈ g.band l r, (g.z i).natAbs ≤ B := by
  choose b hb using g.strip
  refine ⟨(Finset.Icc l r).sup b,fun i hi => (hb (g.role i) i rfl).trans ?_⟩
  exact Finset.le_sup (f:=b) (Finset.mem_Icc.mpr hi)

theorem open_interval (l r : ℤ) (le : l ≤ r) :
    ∃ a b, g.family a b ∧ ((a < l ∧ l ≤ b ∧ b ≤ r) ∨ (l ≤ a ∧ a ≤ r ∧ r < b)) := by
  obtain ⟨i,hi⟩ := g.onto l
  have inside : i ∈ g.band l r := ⟨hi.ge,hi.le.trans le⟩
  obtain ⟨B,h⟩ := g.bounded l r
  by_contra no
  have bound : ∃ H : ℤ, ∀ j ∈ g.band l r, g.z j ≤ H :=
    ⟨B,fun j m => by have := h j m;omega⟩
  have bd : ∀ j ∈ g.band l r, g.mate j ∉ g.band l r → g.z j ≤ g.z i - 1 := by
    intro j hj out
    obtain ⟨p,q⟩ := hj
    change ¬ (l ≤ g.role (g.mate j) ∧ g.role (g.mate j) ≤ r) at out
    exfalso
    rcases lt_or_ge (g.role (g.mate j)) l with lt|ge
    · exact no ⟨_,_,⟨lt.trans_le p,g.mate j,rfl,congrArg g.role (g.paired j)⟩,.inl ⟨lt,p,q⟩⟩
    · exact no ⟨_,_,⟨q.trans_lt (by omega),j,rfl,rfl⟩,.inr ⟨p,q,by omega⟩⟩
  have bad : g.z i ≤ g.z i - 1 := g.toCalls.bound_above g.ha g.hb
    (g.closed l r) bound bd i inside
  omega

/-- The column-crossing consequence used for one reference role. -/
def Contacts := ∀ x : ℤ, ∃ i, g.role i = 0 ∧ (g.pos i).1 = x ∧ g.role (g.mate i) ≠ 0

/-- All three chronological gaps are strict between whole roles.
    This is the column part of the forbidden pair test. -/
def Near (D : ℕ) := ∀ i j, g.role i < min (g.role j) (g.role (g.mate j)) →
    g.role j ≠ g.role (g.mate j) → max (g.role j) (g.role (g.mate j)) < g.role (g.mate i) →
    (g.pos j).1 = (g.pos i).1 → ((g.pos i).2 - (g.pos j).2).natAbs ≤ D

theorem cut_bound {D : ℕ} (contact : g.Contacts) (near : g.Near D) (t : ℤ) :
    ∃ B : ℕ, ∀ i, g.across t i → (g.z i).natAbs ≤ B := by
  obtain ⟨m,h⟩ := g.degree 0
  let l := min t (min 0 (-m))
  let r := max t (max 0 m)
  obtain ⟨B,lim⟩ := g.bounded l r
  refine ⟨B + g.b.natAbs * D,?_⟩
  intro i hi
  obtain ⟨left,right⟩ := hi
  by_cases a : l ≤ g.role i
  · exact le_trans (lim i ⟨a,left.trans (le_max_left _ _)⟩) (Nat.le_add_right _ _)
  by_cases b : g.role (g.mate i) ≤ r
  · have bound := lim (g.mate i) ⟨(min_le_left _ _).trans right.le,b⟩
    rw [z,g.mate_pos] at bound
    exact le_trans bound (Nat.le_add_right _ _)
  obtain ⟨j,hj,x,away⟩ := contact (g.pos i).1
  obtain ⟨lo,hi⟩ := h j hj
  unfold l at a
  unfold r at b
  have close := near i j (by omega) (by omega) (by omega) x
  have base := lim j ⟨by unfold l;omega,by unfold r;omega⟩
  have eq : g.z i = g.z j + g.b*((g.pos i).2-(g.pos j).2) := by
    unfold z height
    rw [x]
    ring
  rw [eq]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add base ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ close

def Width (t : ℤ) (n : ℕ) := ∀ i j, g.across t i → g.across t j →
  (g.z i - g.z j).natAbs ≤ n

theorem finite_width {D : ℕ} (contact : g.Contacts) (near : g.Near D) (t : ℤ) :
    ∃ n, g.Width t n := by
  obtain ⟨B,bd⟩ := g.cut_bound contact near t
  exact ⟨2*B,fun i j p q => by have := bd i p;have := bd j q;omega⟩

end Roles
end Langton.F63
