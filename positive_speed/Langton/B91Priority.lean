import Langton.B91Cross
import Langton.B91Span
import Langton.B91Degree

/-! Interlacing role edges force a strict rank increase. When two roles
coincide we choose the order of the actual endpoints by recurring far
enough in that calendar, keeping both rank and exact partner role. -/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

variable [LocallyFiniteOrder h.Role]
include h

theorem again (esc : Escapes x) (recurs : Recurs x) (w u : Word)
    (ne : h.role w ≠ h.role (w*star)) (j : ℕ) (r : x (w,.rank j) = true) (z : ℤ) :
    ∃ v, h.role v = h.role w ∧ h.role (v*star) = h.role (w*star) ∧
      x (v,.rank j) = true ∧ R < (z - (pos x v).1).natAbs ∧
      (h.role u = h.role w → h.Before u v) := by
  have margin : ∀ᶠ n : ℕ in atTop, h.role u = h.role w → h.Before u (w*tick^n) := by
    by_cases e : h.role u = h.role w
    · exact (h.time_margin w u e.symm).mono fun _ a _ => a.1
    · exact Eventually.of_forall fun _ a => (e a).elim
  obtain ⟨N,b⟩ := eventually_atTop.1 ((h.separate esc w ne z).and margin)
  obtain ⟨i,le,m,p⟩ := (h.repeat_rank recurs w ne j r N).1
  exact ⟨_,h.nrole w i,m,p,(b i le).1.1,(b i le).2⟩

theorem earlier (esc : Escapes x) (recurs : Recurs x) (w u : Word)
    (ne : h.role w ≠ h.role (w*star)) (j : ℕ) (r : x (w,.rank j) = true) (z : ℤ)
    (le : h.role w ≤ h.role u) :
    ∃ v, h.role v = h.role w ∧ h.role (v*star) = h.role (w*star) ∧
      x (v,.rank j) = true ∧ R < (z - (pos x v).1).natAbs ∧ h.Before v u := by
  have margin : ∀ᶠ n : ℕ in atTop, h.Before (w*(tick^n)⁻¹) u := by
    rcases le.eq_or_lt with e|lt
    · exact (h.time_margin w u e).mono fun _ a => a.2
    · exact Eventually.of_forall fun _ => h.before (by rwa [h.prole])
  obtain ⟨N,b⟩ := eventually_atTop.1 ((h.separate esc w ne z).and margin)
  obtain ⟨i,c,m,p⟩ := (h.repeat_rank recurs w ne j r N).2
  exact ⟨_,h.prole w i,m,p,(b i c).1.2,(b i c).2⟩

theorem priority (esc : Escapes x) (recurs : Recurs x) : h.Priority := by
  intro u v j l r s a b c p q diff
  rcases a.eq_or_lt with a|a
  · have d := diff.resolve_left (not_lt.mpr a.ge)
    obtain ⟨w,e,f,t,far,before⟩ := h.again esc recurs v u q.ne l s (pos x u).1
    exact h.cross r t p (by rwa [e,f]) (before a)
      (h.before (by rw [e,← a];exact p)) (h.before (by rwa [f])) far
  rcases c.eq_or_lt with c|c
  · have ne : h.role (v*star) ≠ h.role (v*star*star) := by rw [h.double];exact q.ne'
    obtain ⟨w,e,f,t,far,before⟩ := h.again esc recurs (v*star) (u*star) ne l
      (h.rank_star v l s) (pos x u).1
    rw [h.double] at f
    have last : h.Before (u*star) (w*star*star) := by
      unfold Before
      simpa only [h.twice] using (show ∀ᶠ i in atTop, h.time i (u*star) < h.time i w from before c)
    exact h.cross r (h.rank_star w l t) p (by rwa [h.double,e,f])
      (h.before (by rwa [f])) (h.before (by rw [f,c];exact q)) last
      (by rwa [h.mate_pos])
  · obtain ⟨w,e,f,t,far,before⟩ := h.earlier esc recurs v (u*star) q.ne l s (pos x u).1 b
    exact h.cross r t p (by rwa [e,f]) (h.before (by rwa [e])) before
      (h.before (by rwa [f])) far

end Replay
end
end Langton.F63.B91
