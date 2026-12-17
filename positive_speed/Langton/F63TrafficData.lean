import Langton.F63Graph

/-! # C72: data for consecutive whole traversals of two-row tiles

The arguments of `start` are the list number and traversal number.
A list contains only traversals of a fixed tile. Each traversal takes
two calls at every column and two consecutive traversals of one list
have opposite directions. The lists need not occupy disjoint time spans.
-/

namespace Langton.F63.Traffic

structure Lists (G n : ℕ) where
  g : ℕ → ℕ
  start : ℕ → ℕ → ℕ
  east : ℕ → ℕ → Bool
  left : ℕ → ℤ
  space : ∀ a t : ℕ, a < G → t+1 < g a → start a t + 2*n ≤ start a (t+1)
  alt : ∀ a t : ℕ, a < G → t+1 < g a → east a (t+1) = !(east a t)

/-- First of the two shifted endpoint dates at column j in a traversal. -/
def Lists.slot {G n} (d : Lists G n) (a t j : ℕ) :=
  d.start a t + 2*(if d.east a t then j else n-1-j) + 1

/-- One version for each boundary between two successive traversals,
at each column. The date convention is the one in F63Trace. -/
structure Versions {G n : ℕ} (d : Lists G n) (S : Finset V) where
  v : ℕ → ℕ → ℕ → V
  mem : ∀ a t j : ℕ, a < G → t+1 < d.g a → j < n → v a t j ∈ S
  col : ∀ a t j : ℕ, a < G → t+1 < d.g a → j < n →
    (v a t j).site.1 = d.left a + (j:ℤ)
  write : ∀ a t j : ℕ, a < G → t+1 < d.g a → j < n →
    d.slot a t j ≤ (v a t j).w ∧ (v a t j).w ≤ d.slot a t j + 1
  erase : ∀ a t j : ℕ, a < G → t+1 < d.g a → j < n →
    d.slot a (t+1) j ≤ (v a t j).r ∧ (v a t j).r ≤ d.slot a (t+1) j + 1
  uniq : ∀ a t j b s i : ℕ,
    a < G → t+1 < d.g a → j < n → b < G → s+1 < d.g b → i < n →
    v a t j = v b s i → a=b ∧ t=s ∧ j=i

end Langton.F63.Traffic
