import Langton.B91Position
import Langton.F63Extrema

/-! Calendar neighbors and paint mates in the limit. -/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)


theorem endpoints (w : Word) : ∀ᶠ i in atTop,
    ((h.vert i w).w = h.time i w + 1 ∧ (h.vert i w).r = h.time i (w*star) + 1) ∨
    ((h.vert i w).r = h.time i w + 1 ∧ (h.vert i w).w = h.time i (w*star) + 1) := by
  filter_upwards [h.good w] with i a
  unfold time
  rw [h.star_time]
  exact (A (h.n i)).ends _ a.1

theorem outgoing (w : Word) (e : Far x w (w*star)) :
    ∀ᶠ i in atTop, (h.vert i w).w = h.time i w + 1 ∧ (h.vert i w).r = h.time i (w*star) + 1 := by
  filter_upwards [h.endpoints w,h.far_time _ _ e 1,h.at_vertex w] with i a b c
  have := ((A (h.n i)).sound _ c.1).order
  omega

theorem incoming (w : Word) (e : Far x (w*star) w) :
    ∀ᶠ i in atTop, (h.vert i w).r = h.time i w + 1 ∧ (h.vert i w).w = h.time i (w*star) + 1 := by
  filter_upwards [h.endpoints w,h.far_time _ _ e 1,h.at_vertex w] with i a b c
  have := ((A (h.n i)).sound _ c.1).order
  omega

theorem rank (w : Word) {j : ℕ} (e : x (w,.rank j) = true) :
    ∀ᶠ i in atTop, (A (h.n i)).ρ (h.vert i w) = j := by
  filter_upwards [h.agrees w (.rank j)] with i a
  rw [e] at a
  simpa [Recording.root,Recording.asks,vert,idx] using a

theorem color (w : Word) : ∀ᶠ i in atTop, read (A (h.n i)).c (h.time i w) = x (w,.black) :=
  h.agrees w .black

theorem twice (w : Word) : ∀ i, h.time i (w*star*star) = h.time i w := by
  intro i
  unfold time
  rw [h.star_time,h.star_time,(A (h.n i)).partner_involutive]

include h

theorem rank_exists (w : Word) : ∃ j < k, x (w,.rank j) = true := by
  have all := eventually_all.mpr (fun j : Fin k => h.agrees w (.rank j))
  obtain ⟨i,a,c⟩ := (all.and (h.at_vertex w)).exists
  let j : Fin k := ⟨_,(A (h.n i)).ranked.1 _ c.1⟩
  refine ⟨j,j.isLt,?_⟩
  rw [← a j]
  simp [Recording.root,Recording.asks,j,vert,idx]

theorem mate_pos (w : Word) : pos x (w*star) = pos x w := by
  obtain ⟨i,a,b,c⟩ := ((h.partner_site w).and ((h.position w).and (h.position (w*star)))).exists
  rw [b,c] at a
  exact add_right_cancel a

theorem mate_color (w : Word) : x (w*star,.black) = !(x (w,.black)) := by
  obtain ⟨i,a,b,c,d⟩ := ((h.endpoints w).and ((h.at_vertex w).and
    ((h.color w).and (h.color (w*star))))).exists
  have v := (A (h.n i)).sound _ b.1
  rw [← c,← d]
  rcases a with ⟨p,q⟩|⟨p,q⟩
  · rw [(v.writer _ p).2,(v.eraser _ q (h.idx i (w*star)).isLt).2];rfl
  · rw [(v.eraser _ p (h.idx i w).isLt).2,(v.writer _ q).2];rfl

theorem white (w : Word) (e : Far x w (w*star)) : x (w,.black) = false := by
  obtain ⟨i,a,b,c⟩ := ((h.outgoing w e).and ((h.at_vertex w).and (h.color w))).exists
  exact c.symm.trans (((A (h.n i)).sound _ b.1).writer _ a.1).2

