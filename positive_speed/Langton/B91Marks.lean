import Langton.B91Replay

/-! # B91. Calendar recurrence and column transience on rooted films

An external call is labelled by its temporal polarity, rank and the
number of distinct intervening roles. The span test is a countable
union of countable tests on words. Recurrence refers to the exact number
of intervening roles, with no choice of names for individual roles.
-/

namespace Langton.F63.B91
open MeasureTheory Filter
noncomputable section

/-- At least m intermediate roles, witnessed by pairwise distinct roles. -/
def Span (x : Film) (u v : Word) (m : ℕ) :=
  ∃ f : Fin m → Word, ∀ i, Far x u (f i) ∧ Far x (f i) v ∧
    ∀ j, i ≠ j → ¬ Same x (f i) (f j)

/-- True for an incoming event, false for an outgoing event. -/
def External (x : Film) (w : Word) (b : Bool) :=
  if b then Far x (w*star) w else Far x w (w*star)

def SpanMark (x : Film) (w : Word) (b : Bool) (j m : ℕ) :=
  External x w b ∧ x (w,.rank j) = true ∧
    (if b then Span x (w*star) w m else Span x w (w*star) m) ∧
    ¬ (if b then Span x (w*star) w (m+1) else Span x w (w*star) (m+1))

def Recurs (x : Film) :=
  ∀ w b j m, SpanMark x w b j m → ∀ N : ℕ,
    (∃ i : ℕ, N ≤ i ∧ SpanMark x (w*tick^i) b j m) ∧
    (∃ i : ℕ, N ≤ i ∧ SpanMark x (w*(tick^i)⁻¹) b j m)

def ColumnCap (x : Film) (K : ℕ) :=
  ∀ (col b : Bool) (s : Finset ℕ), (∀ i ∈ s,
    axis col (pos x (tick^i)) = 0 ∧ External x (tick^i) b) → s.card ≤ K

def Escapes (x : Film) :=
  ∀ w b, External x w b → ∀ col,
    (Tendsto (fun i : ℕ => axis col (pos x (w*tick^i))) atTop atTop ∧
      Tendsto (fun i : ℕ => axis col (pos x (w*(tick^i)⁻¹))) atTop atBot) ∨
    (Tendsto (fun i : ℕ => axis col (pos x (w*tick^i))) atTop atBot ∧
      Tendsto (fun i : ℕ => axis col (pos x (w*(tick^i)⁻¹))) atTop atTop)

end
end Langton.F63.B91
