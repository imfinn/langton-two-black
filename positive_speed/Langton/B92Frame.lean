import Langton.B92Grid
import Langton.B92Base

/-! Data on a stationary sample sufficient for one finite renewal grid. -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

def writer (s : Fin m → Word) (q : Slots m) (j : Fin m) (c : Bool) (i : Fin m) :=
  s j * tick^(q j c i)

namespace Replay
def CopyAt (x : Film) (U : Motion) (w : Word) :=
  ∀ z : ℤ, pos x (w*tick^z) = pos x w + U.path z ∧ signed x (w*tick^z) = U.letter z

structure Frame (h : Replay A x) (M : ℕ) (U : Motion)
    (O s : Fin m → Word) (q : Slots m) : Prop where
  geometry : Layout m M U (fun i => pos x (O i)) (fun j => pos x (s j)) q
  source : ∀ j, CopyAt x U (s j)
  chain : ∀ i a, i < a → h.role (O a) < h.role (O i) ∧ h.role (O i*star) < h.role (O a*star)
  outer : ∀ i, h.role (O i) < h.role (O i*star)
  contains : ∀ a j c i, h.role (O a) < h.role (s j) ∧
    h.role (writer s q j c i*star) < h.role (O a*star)
  ext : ∀ j c i, h.role (s j) < h.role (writer s q j c i*star)
  blocks : ∀ j l, j < l → ∀ c i, h.role (writer s q j c i*star) < h.role (s l)
  ranks : ∀ j c, ∃ r : ℕ, ∀ i, x (writer s q j c i,.rank r) = true

end Replay
end
end Langton.F63.B92
