import Langton.B92Frame
import Langton.B92Outer
import Langton.B92Rec

/-! # Terminal teeth on a pure source

A White call on an ordinary source has no later use in that lift exactly
when its actual mate lies on a later calendar. Every row and column has
such a terminal. Both assertions refer to the full two-sided trace.
-/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Replay
variable (h : Replay A x) {w v : Word} {U : Motion}
include h

theorem at_offset (e : h.role v = h.role w) :
    ∃ z : ℤ, pos x v = pos x (w*tick^z) ∧ h.role (v*star) = h.role (w*tick^z*star) := by
  obtain ⟨z,p⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e.symm)
  have timeEq : ∀ᶠ i in atTop, h.time i v = h.time i (w*tick^z) := by
    filter_upwards [p,h.ztime w z] with i a b
    omega
  refine ⟨z,?_,(h.same _ _).mpr ((h.same_iff _ _).mpr ⟨0,?_⟩)⟩
  · obtain ⟨i,a,b,c⟩ := (timeEq.and ((h.position v).and (h.position (w*tick^z)))).exists
    unfold state at b c
    rw [a,c] at b
    exact (add_right_cancel b).symm
  · filter_upwards [timeEq] with i a
    have b : h.idx i v = h.idx i (w*tick^z) := Fin.ext a
    unfold time
    rw [h.star_time,h.star_time,b,add_zero]

theorem terminal_iff (src : h.Source (h.role w)) (cp : CopyAt x U w) (z : ℤ) :
    U.Terminal z ↔ h.role w < h.role (w*tick^z*star) := by
  let u := w*tick^z
  have ru : h.role u = h.role w := h.zrole w z
  have readEq : (U.letter z).2 = x (u,.black) := congrArg Prod.snd (cp z).2.symm
  constructor
  · rintro ⟨white,last⟩
    apply lt_of_le_of_ne (src u ru)
    intro eq
    obtain ⟨t,a⟩ := (h.same_iff _ _).mp ((h.same _ _).mp eq)
    have site : pos x (u*star) = pos x (w*tick^t) := by
      obtain ⟨i,e,b,c,d⟩ := (a.and ((h.ztime w t).and
        ((h.position (u*star)).and (h.position (w*tick^t))))).exists
      have f : h.time i (u*star) = h.time i (w*tick^t) := by omega
      unfold state at c d
      rw [f,d] at c
      exact (add_right_cancel c).symm
    rw [h.mate_pos,show u = w*tick^z from rfl,(cp z).1,(cp t).1] at site
    apply last t _ (add_left_cancel site.symm)
    obtain ⟨i,p,b,c,d,f⟩ := (a.and ((h.ztime w z).and ((h.endpoints u).and
      ((h.at_vertex u).and (h.color u))))).exists
    have s := (A (h.n i)).sound _ d.1
    have := s.order
    change (h.time i u : ℤ) = _ at b
    change (h.time i (u*star) : ℤ) = _ at p
    rcases c with c|c
    · omega
    · have er := (s.eraser _ c.1 (h.idx i u).isLt).2
      rw [f,← readEq,white] at er
      contradiction
  · intro e
    have far : Far x u (u*star) := (h.less _ _).mp (ru.trans_lt e)
    refine ⟨readEq.trans (h.white _ far),?_⟩
    intro t lt same
    have f : Far x (w*tick^t) (u*star) :=
      (h.less _ _).mp ((h.zrole w t).trans_lt e)
    obtain ⟨i,a,b,c,d,f₁,f₂,g⟩ := ((h.ztime w z).and ((h.ztime w t).and
      ((h.outgoing u far).and ((h.at_vertex u).and ((h.position u).and
        ((h.position (w*tick^t)).and (h.far_time _ _ f 1))))))).exists
    change (h.time i u : ℤ) = _ at a
    apply ((A (h.n i)).sound _ d.1).unused (h.time i (w*tick^t)) (by omega) (by omega)
    change (h.state i (w*tick^t)).pos = _
    rw [f₂,(cp t).1,same,← (cp z).1]
    exact f₁.symm.trans d.2

theorem terminal_axis (esc : Escapes x) (src : h.Source (h.role w))
    (cp : CopyAt x U w) (c : Bool) (r : ℤ) :
    ∃ z : ℤ, U.Terminal z ∧ axis c (pos x (w*tick^z)) = r := by
  obtain ⟨v,p,a,b⟩ := h.touches_axis esc (h.role w) c r
  obtain ⟨z,e,g⟩ := h.at_offset p
  exact ⟨z,(h.terminal_iff src cp _).mpr (by rw [← g]; exact (src v p).lt_of_ne b.symm),
    by rwa [← e]⟩

end Replay
end
end Langton.F63.B92
