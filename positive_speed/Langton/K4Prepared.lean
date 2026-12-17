import Langton.K4Colors
import Langton.K4Window
import Langton.K4Enumerate

/-! # A periodic opening mask forces periodic support and last Whites -/
namespace Langton.F63.B92.Replay
open K4 Finset
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- The spacing bound is independent of the location of each role's strip.
No periodicity of the receiving role is assumed. -/
theorem prepared_of_width (esc : Escapes x) (v : Point) (vx : 0 < v.1)
    (vy : v.2 ≠ 0) (W : ℕ) (width : ∀ u w, h.role u = h.role w →
      (normal v (pos x u) - normal v (pos x w)).natAbs ≤ W) :
    h.Prepared v := by
  classical
  obtain ⟨M,columns⟩ := h.column_calls_of_width v vx vy W width
  intro P pp
  refine ⟨labelCount M W * P,?_⟩
  intro j period
  obtain ⟨w,rfl,b,en⟩ := h.dates_for_role esc j
  let dates (c : ℤ) := Classical.choice (en c)
  apply global_period b
  intro l
  obtain ⟨c,d,m,mp,mb,dvd,le,cols,same⟩ := find_seams vx M W P pp dates l
  let s := orient b (m • v)
  have per : PeriodicSet (h.entry (h.role w)) s :=
    (PeriodicSet.oriented b).mpr (period.multiple dvd)
  have flat : normal v s = 0 := by
    have zero : normal v (m • v) = 0 := by rw [map_nsmul,K4.normal_self,smul_zero]
    unfold s orient
    split
    · exact zero
    · rw [map_neg,zero,neg_zero]
  have hist := h.match_dates (dates c) (dates d) vx cols flat same (columns w)
    (fun t => width _ _ (h.zrole w t)) (h.same_ink (dates c) (dates d) s per)
  refine ⟨m,mp,mb,?_⟩
  intro z hz
  apply h.same_eastern (dates c) (dates d) s (fun i => (hist i).1)
    (fun i => (hist i).2) z (le.trans hz)
  rw [← cols,east_add]
  exact add_le_add_right (le.trans hz) _

end Langton.F63.B92.Replay
