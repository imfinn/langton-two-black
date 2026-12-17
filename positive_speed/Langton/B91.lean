import Langton.B91Matched
import Langton.B91Sign

/-!
# B91. A linear alternative for finite recordings

We construct a stationary law on rooted matched calls, invariant under both
calendar and mate shifts. In each replay the chronological roles are the
classes of calls at bounded time difference. Almost surely the role graph
has opposite coordinate ends and exact-span recurrence. These properties
suffice for a quadrant obstruction, before any construction of periodic
representatives or of a shift along the ordered set of roles.

The original stronger transfer implication follows because its premise is
impossible. The finite estimate can also be obtained directly from
`no_sparse` via `sequence_iff`.
-/
namespace Langton.F63.B91
open MeasureTheory Filter
noncomputable section

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Replay
variable (h : Replay A x)
include h

/-- In a replay with the two almost sure properties, role intervals are
finite. Recurring span marks now identify individual neighbors. -/
theorem impossible (fin : ∀ a b : h.Role, (Set.Icc a b).Finite)
    (p : h.Priority) (esc : Escapes x) (recurs : Recurs x) : False := by
  letI : LocallyFiniteOrder h.Role := LocallyFiniteOrder.ofFiniteIcc fin
  have edge (w : Word) (ne : h.role w ≠ h.role (w*star)) (N : ℕ) :
      ∃ i : ℕ, N ≤ i ∧ h.role (w*tick^i*star) = h.role (w*star) := by
    obtain ⟨j,_,a⟩ := h.rank_exists w
    obtain ⟨i,b,c,_⟩ := (h.repeat_rank recurs w ne j a N).1
    exact ⟨i,b,c⟩
  obtain ⟨b,hb,q⟩ := h.common_sign esc h.marks edge
  exact no_quadrant h.calls h.role (h.role 1) b D hb
    (fun i => by simpa [calls] using h.prole i 1)
    (fun i => by simpa [calls] using h.nrole i 1)
    h.double q (h.degree p _) (h.touches esc _) h.near (h.cover p)

end Replay

theorem no_sparse (A : ℕ → Recording R k D L) : ¬ Sparse A := by
  intro sp
  obtain ⟨μ,_,prob,_,_,_,all⟩ := stationary_graph A sp
  letI : IsProbabilityMeasure μ := prob
  obtain ⟨x,h,_,_,_,fin,p,esc,recurs⟩ := all.exists
  exact h.impossible fin p esc recurs

/-- Discharge the exact interface in F63Bridge. The stronger model
requested there is never needed because the sparse sequence cannot exist. -/
theorem transfer (R k D L : ℕ) : Transfer R k D L :=
  fun A sp => (no_sparse A sp).elim

theorem residual (R k D L : ℕ) : Residual R k 2 D L := by
  by_contra n
  obtain ⟨A,sp⟩ := sequence_iff.mp n
  exact no_sparse A sp

theorem estimate (hk : 0 < k) (hl : 0 < L) : LineEstimate R k 2 D L :=
  (reduce_lines hk (by decide : 0 < 2) hl).mpr (residual R k D L)

/-- For genuine recorded versions, a positive fraction of all dates
is accounted for by omissions, crossing paths, and aligned nested pairs. -/
theorem linear (hk : 0 < k) (hl : 0 < L) :
    ∃ C T₀ : ℕ, 0 < C ∧ ∀ (c : State) (T : ℕ) (S : Finset V), T₀ ≤ T →
      (∀ I ∈ S, Genuine c T I) →
      ∃ P Q, Packing S R k P ∧ NestPacking S 2 D L Q ∧
        T ≤ C * ((holes S T).card + P.card + Q.card) :=
  linear_of_transfer hk hl (transfer R k D L)

end
end Langton.F63.B91
