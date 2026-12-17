import Langton.B92Terminal

/-! Registrations of one oriented source motion on disjoint calendar intervals.
All base calls are in the same column. Vertical translations are multiples
of the period displacement in y. -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Replay

structure Blocks (h : Replay A x) (m M : ℕ) (U : Motion) where
  base : Word
  source : h.Source (h.role base)
  motion : CopyAt x U base
  s : Fin m → Word
  pure : ∀ j, h.Source (h.role (s j))
  copies : ∀ j, CopyAt x U (s j)
  separate : ∀ j l, j < l → ∀ w, h.role w = h.role (s j) → h.role (w*star) < h.role (s l)
  g : Fin m → ℤ
  shift : ∀ j, pos x (s j) = pos x base + (0,g j * U.drift.2)
  spread : (∀ j, g j = 0) ∨ ∀ j l, j ≠ l → M < (g j - g l).natAbs
  low : h.Role
  high : h.Role
  le : low ≤ high
  left : ∀ j, low ≤ h.role (s j)
  right : ∀ j w, h.role w = h.role (s j) → h.role (w*star) ≤ high

end Replay
end
end Langton.F63.B92
