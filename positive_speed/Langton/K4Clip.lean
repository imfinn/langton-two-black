import Langton.K4Restrict
import Langton.F63Effective

/-!
# Clipping extreme internal versions on a four-rank replay

A fixed finite interval of a role eventually has no missing endpoints.
We can therefore run the finite, two-sided return clocks on a same-role
pair. In particular every internal pair of rank zero or three is short.
-/

namespace Langton.F63.B92.Replay
open Filter Finset

variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)
include h

/-- Every fixed native time window about one replay call is eventually covered. -/
theorem full_window (w : Word) (M : ℕ) :
    ∀ᶠ i in atTop, ∀ t : ℕ, h.time i w ≤ t + M → t ≤ h.time i w + M →
      Has (A (h.n i)).S t := by
  filter_upwards [(eventually_all_finset (Icc (-(M:ℤ)) (M:ℤ))).mpr
    (fun d _ => (h.ztime w d).and (h.good (w*tick^d)))] with i calls
  intro t l u
  obtain ⟨eq,m,_⟩ := calls ((t:ℤ) - h.time i w) (mem_Icc.mpr (by omega))
  rw [show t = h.time i (w*tick^((t:ℤ) - h.time i w)) by omega]
  exact m

/-- The entire lifetime of an internal version can be replayed at once. -/
theorem internal_covered (w : Word) (same : h.role w = h.role (w*star)) :
    ∀ᶠ i in atTop, ∀ t : ℕ, (h.vert i w).w ≤ t + 1 → t < (h.vert i w).r →
      Has (A (h.n i)).S t := by
  obtain ⟨z,e⟩ := (h.same_iff _ _).mp ((h.same _ _).mp same)
  filter_upwards [h.full_window w z.natAbs, h.endpoints w,e] with i cov ends shift
  exact fun t _ _ => cov t (by omega) (by omega)

/-- The first peel of the finite return-clock argument rules out a long
extreme internal version, uniformly in its role and position. -/
theorem extreme_internal (w : Word) (same : h.role w = h.role (w*star)) {j : ℕ}
    (rk : x (w,.rank j) = true) (lo : j ≠ 1) (hi : j ≠ 2) :
    ∃ z : ℤ, z.natAbs ≤ max R (raceClock R 4 R) ∧
      ∀ᶠ i in atTop, (h.time i (w*star) : ℤ) = h.time i w + z := by
  obtain ⟨z,e⟩ := (h.same_iff _ _).mp ((h.same _ _).mp same)
  refine ⟨z,?_,e⟩
  obtain ⟨i,cov,ends,shift,atv,rank⟩ := ((h.internal_covered w same).and
    ((h.endpoints w).and (e.and ((h.at_vertex w).and (h.rank w rk))))).exists
  let a := A (h.n i)
  let I := h.vert i w
  have m : I ∈ a.S := atv.1
  have order := (a.sound _ m).order
  obtain ⟨l,u⟩ := a.full _ m
  have g : Good a.S a.T R 4 a.ρ (raceClock R 4) 0 (I.w - 1) I.r := by
    refine ⟨u,fun t t₁ t₂ => cov t (by change I.w ≤ t + 1; omega) t₂,?_⟩
    intro J q peel
    unfold Peeled at peel
    have := a.ranked.1 J q
    omega
  have peel : Peeled 4 a.ρ (0+1) I := by
    unfold Peeled
    change a.ρ I = j at rank
    omega
  have short := (internal (effective_clock R 4) a.sound a.ranked g m peel
    (by omega) le_rfl).2
  change I.r ≤ I.w + max R (raceClock R 4 R) at short
  dsimp only [I] at short order
  omega

end Langton.F63.B92.Replay
