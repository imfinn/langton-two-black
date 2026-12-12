import Langton.SquareBoundary

/-!
# Return direction in a pair of adjacent columns

Following the two-row bounce idea of Etse §4.3.1 and the two-column
moment argument in the Langton research archive (#606, §§2–3).
Use coordinates in which the entry row is 0 and the first vertical step
points up. On a successful internal crossing both bits at the row flip.
We retain the intervening rows, so the return constraint is chronological.
No assumption is made on the paint at entry or the neighboring columns.
-/

namespace Langton.PairGate

abbrev Bits := ℤ → ℤ → Bool

def both (B : Bits) (k : ℤ) (b : Bool) : Prop := B k 0 = b ∧ B k 1 = b

/-- A vertical arrival at level k, with forward direction d. The first
traversal may reverse at a level t. On the way back the lower corridor is
still closed to forward travel. A third traversal must exit at t. -/
inductive Seen (B : Bits) : ℤ → Bool → Prop where
  | first {k} (pos : 0 < k) (base : B 0 1 = true)
      (below : ∀ j, 0 < j → j < k → both B j false) : Seen B k true
  | back {k t} (pos : 0 ≤ k) (lt : k < t) (base : B 0 1 = true)
      (below : ∀ j, 0 < j → j ≤ k → both B j false)
      (above : ∀ j, k < j → j < t → both B j true)
      (top : B t (t%2) = false) : Seen B k false
  | last {k t} (pos : 0 < k) (le : k ≤ t)
      (above : ∀ j, k ≤ j → j < t → both B j true)
      (top : B t (t%2) = false) : Seen B k true

theorem both.at_col {B : Bits} {k x : ℤ} {b : Bool} (h : both B k b)
    (hx : x = 0 ∨ x = 1) : B k x = b := by
  rcases hx with rfl|rfl
  · exact h.1
  · exact h.2

theorem Seen.exit {B : Bits} {k : ℤ} {d : Bool} (h : Seen B k d)
    (odd : k%2 = 1) (failed : B k 1 ≠ d) : 0 < k ∧ d = true := by
  cases h with
  | first pos | last pos => exact ⟨pos,rfl⟩
  | back pos _ _ below =>
    exact False.elim (failed (below k (by omega) le_rfl).2)

theorem Seen.cross {B C : Bits} {k : ℤ} {d e : Bool} (h : Seen B k d)
    (accept : B k (k%2) = d) (leave : B k (1-k%2) = e)
    (same : ∀ j, j ≠ k → C j = B j)
    (flip : ∀ i, i = 0 ∨ i = 1 → C k i = !(B k i)) :
    Seen C (k + if e then 1 else -1) e := by
  have transfer (j) (b) (hne : j ≠ k) : both B j b → both C j b := by
    unfold both
    rw [same j hne]
    exact id
  have put (hd : e = d) : both C k (!d) := by
    unfold both
    rw [flip 0 (Or.inl rfl),flip 1 (Or.inr rfl)]
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h'|h' <;>
      simp [h',hd] at accept leave <;> simp [accept,leave]
  cases h with
  | first pos base below =>
    cases e
    · simp only [Bool.false_eq_true,↓reduceIte]
      refine Seen.back (t:=k) (by omega) (by omega) (by rw [same 0 (by omega),base])
        (fun j h₁ h₂ => transfer j _ (by omega) (below j h₁ (by omega))) ?_ ?_
      · intro j hj hj'; omega
      · rw [flip _ (by omega),accept]; rfl
    · simp only [↓reduceIte]
      refine Seen.first (by omega) (by rw [same 0 (by omega),base]) ?_
      intro j h₁ h₂
      by_cases he : j = k
      · subst j; exact put rfl
      · exact transfer j _ he (below j h₁ (by omega))
  | @back t pos lt base below above top =>
    have top' : C t (t%2) = false := by rw [same t (by omega),top]
    by_cases hz : k = 0
    · subst k
      have he : e = true := by simpa using leave.symm.trans (by simpa using base : B 0 (1-0%2) = true)
      rw [he]
      simp only [↓reduceIte]
      exact Seen.last (by omega) (by omega)
        (fun j l u => transfer j _ (by omega) (above j (by omega) u)) top'
    · have he := leave.symm.trans ((below k (by omega) le_rfl).at_col (by omega))
      rw [he]
      simp only [Bool.false_eq_true,↓reduceIte]
      refine Seen.back (by omega) (by omega) (by rw [same 0 (by omega),base])
        (fun j l u => transfer j _ (by omega) (below j l (by omega))) ?_ top'
      intro j l u
      by_cases he : j = k
      · subst j; exact put (leave.symm.trans ((below k (by omega) le_rfl).at_col (by omega)))
      · exact transfer j _ he (above j (by omega) u)
  | @last t pos le above top =>
    have lt : k < t := by
      apply lt_of_le_of_ne le
      intro eq
      subst t; simp [top] at accept
    have he := leave.symm.trans ((above k le_rfl lt).at_col (by omega))
    rw [he]
    simp only [↓reduceIte]
    exact Seen.last (by omega) (by omega)
      (fun j l u => transfer j _ (by omega) (above j (by omega) u))
      (by rw [same _ (by omega),top])

end Langton.PairGate
