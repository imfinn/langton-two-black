import Langton.B91Replay

/-! The limiting calls inherit actual lattice displacements, even though the
absolute positions of the sampled roots have no uniform bound. -/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

abbrev state (i : ℕ) (w : Word) := run (A (h.n i)).c (h.time i w)
abbrev vert (i : ℕ) (w : Word) := (A (h.n i)).vertex (h.idx i w)

theorem at_vertex (w : Word) :
    ∀ᶠ i in atTop, h.vert i w ∈ (A (h.n i)).S ∧ (h.state i w).pos = (h.vert i w).site := by
  filter_upwards [h.good w] with i a
  obtain ⟨m,e⟩ := (A (h.n i)).chosen _ a.1
  exact ⟨m,(atCall ((A (h.n i)).sound _ m) (h.idx i w).isLt e).1⟩

theorem partner_site (w : Word) :
    ∀ᶠ i in atTop, (h.state i (w*star)).pos = (h.state i w).pos := by
  filter_upwards [h.good w,h.at_vertex w,h.at_vertex (w*star)] with i a b c
  rw [b.2,c.2,vert,h.star_time,((A (h.n i)).partner_spec _ a.1).2]

def hd (x : Film) (w : Word) : Dir :=
  if p : ∃ d, x (w,.dir d) = true then p.choose else .east

theorem direction (w : Word) :
    ∀ᶠ i in atTop, (h.state i w).dir = hd x w := by
  have all := eventually_all.mpr (fun d : Dir => h.agrees w (.dir d))
  have p : ∃ d, x (w,.dir d) = true := by
    obtain ⟨i,b⟩ := all.exists
    refine ⟨(h.state i w).dir,?_⟩
    rw [← b]
    simp [Recording.root,Recording.asks,state,time,idx]
  rw [hd,dif_pos p]
  filter_upwards [h.agrees w (.dir p.choose)] with i a
  rw [p.choose_spec] at a
  simpa [Recording.root,Recording.asks,state,time,idx] using a

theorem step_pos (w : Word) :
    ∀ᶠ i in atTop, (h.state i (w*tick)).pos = (h.state i w).pos + vec (hd x (w*tick)) := by
  filter_upwards [h.direction (w*tick),h.tick_time w] with i a b
  rw [← a]
  unfold state
  rw [b]; rfl

theorem offset (v : Word) : ∀ u : Word, ∃ p : Point, ∀ᶠ i in atTop,
    (h.state i (u*v)).pos = (h.state i u).pos + p := by
  induction v using FreeGroup.induction_on with
  | C1 => exact fun u => ⟨0,by simp⟩
  | Cp b =>
    intro u
    cases b
    · exact ⟨_,h.step_pos u⟩
    · exact ⟨0,by simpa using h.partner_site u⟩
  | Ci b ih =>
    intro u
    obtain ⟨p,e⟩ := ih (u * (FreeGroup.of b)⁻¹)
    refine ⟨-p,?_⟩
    filter_upwards [e] with i a
    change (h.state i (u*(FreeGroup.of b)⁻¹*FreeGroup.of b)).pos = _ at a
    rw [inv_mul_cancel_right] at a
    rw [a,add_neg_cancel_right];rfl
  | Cm v w a b =>
    intro u
    obtain ⟨p,e⟩ := a u
    obtain ⟨q,f⟩ := b (u*v)
    refine ⟨p+q,?_⟩
    filter_upwards [e,f] with i c d
    rw [← mul_assoc,d,c,add_assoc]

theorem query (u v : Word) (p : Point) :
    ∀ᶠ i in atTop, (rebase u x (1,.atSite v p) = true ↔
      (h.state i (u*v)).pos - (h.state i u).pos = p) := by
  filter_upwards [h.agrees u (.atSite v p)] with i a
  simp only [rebase,mul_one,← a,Recording.root,Recording.asks,state,time,idx,
    Recording.move_mul,decide_eq_true_eq]

theorem position' (u v : Word) : ∀ᶠ i in atTop,
    (h.state i (u*v)).pos - (h.state i u).pos = pos (rebase u x) v := by
  obtain ⟨p,e⟩ := h.offset v u
  have ex : ∃ a, rebase u x (1,.atSite v a) = true := by
    obtain ⟨i,b,c⟩ := (e.and (h.query u v p)).exists
    exact ⟨p,c.mpr (by rw [b,add_sub_cancel_left])⟩
  rw [pos,dif_pos ex]
  exact (h.query u v _).mono fun _ a => a.mp ex.choose_spec

theorem position (v : Word) : ∀ᶠ i in atTop,
    (h.state i v).pos = pos x v + (h.state i 1).pos := by
  simpa only [one_mul,rebase_one,sub_eq_iff_eq_add] using h.position' 1 v

include h

theorem recenter (w v : Word) : pos (rebase w x) v = pos x (w*v) - pos x w := by
  obtain ⟨i,a,b,c⟩ := ((h.position' w v).and ((h.position (w*v)).and (h.position w))).exists
  rw [← a,b,c,add_sub_add_right_eq_sub]

theorem at_site (w : Word) (p : Point) : x (1,.atSite w p) = true ↔ pos x w = p := by
  obtain ⟨i,a,b⟩ := ((h.position' 1 w).and (h.query 1 w p)).exists
  rwa [a,rebase_one] at b

theorem pos_one : pos x 1 = 0 := by simpa using h.recenter 1 1

theorem step_eq (w : Word) : pos x (w*tick) = pos x w + vec (hd x (w*tick)) := by
  obtain ⟨i,a,b,c⟩ := ((h.step_pos w).and ((h.position (w*tick)).and (h.position w))).exists
  rw [b,c,add_right_comm (pos x w)] at a
  exact add_right_cancel a

theorem tick_dist (w : Word) (col : Bool) :
    (axis col (pos x (w*tick)) - axis col (pos x w)).natAbs ≤ 1 := by
  rw [h.step_eq]
  cases hd x (w*tick) <;> cases col <;> simp [axis,vec]

end Replay
end
end Langton.F63.B91
