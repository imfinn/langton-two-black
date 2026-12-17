import Langton.F63Reflections
import Langton.F63TrafficExterior

/-! C72. Flat, ungrouped pieces on a half-open interval. E contains
    interruption starts, U contains the uncovered dates. -/
namespace Langton.F63.Traffic
open Finset

def tileAt (c : State) (x : ℤ) (n t : ℕ) : ℕ := ((run c t).pos.1 - x).toNat / n

def WholeAt (c : State) (x y : ℤ) (W n t : ℕ) : Prop :=
  tileAt c x n t < W/n ∧ ∃ east : Bool,
    (∀ j < n, Column c (slotDate n t east j) (x + ↑(tileAt c x n t * n) + j) y) ∧
    (vec (run c (slotDate n t east 0)).dir).1 = (if east then 1 else -1)

structure Pieces (c : State) (x y : ℤ) (W n a b : ℕ) (S E U : Finset ℕ) : Prop where
  valid : ∀ t ∈ S, a ≤ t ∧ t + 2*n ≤ b ∧ WholeAt c x y W n t
  space : ∀ t ∈ S, ∀ u ∈ S, t < u → t + 2*n ≤ u
  events : E ⊆ Ico a b
  extra : U ⊆ Ico a b
  cover : ∀ t, a ≤ t → t < b → InRect x y W (run c t).pos →
    (∃ s ∈ S, s ≤ t ∧ t < s + 2*n) ∨ t ∈ U
  paid : ∀ t ∈ U, ∃ e ∈ E, e ≤ t ∧ tileAt c x n e = tileAt c x n t ∧
    ∀ s ∈ S, s < e ∨ t < s

def Cut (c : State) (x y : ℤ) (W n a b events extra : ℕ) :=
  ∃ S E U, Pieces c x y W n a b S E U ∧ E.card ≤ events ∧ U.card ≤ extra

def PhaseCut (c : State) (x y : ℤ) (W n : ℕ) : Prop :=
  ∀ (a m : ℕ) (d : ℤ), (d = 1 ∨ d = -1) →
    (∀ i < m, Column c (a+2*i) ((run c a).pos.1 + (i:ℤ)*d) y ∧
      (vec (run c (a+2*i)).dir).1 = d ∧ InRect x y W (run c (a+2*i)).pos) →
    Cut c x y W n a (a+2*m) 2 (4*(n-1))

def VisitCut (c : State) (x y : ℤ) (W n : ℕ) : Prop :=
  ∀ a b, a ≤ b → (∀ t, a ≤ t → t < b → InRect x y W (run c t).pos) →
    Cut c x y W n a b 10 (12*n-6)

end Langton.F63.Traffic
