import Langton.B91Order

/-! Check the local ant rule and same-column exclusion in the limiting calls. -/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

private theorem checker (c : State) (t : ℕ) :
    ((run c t).pos.1 + (run c t).pos.2 + (horizontal (run c t).dir).toNat) % 2 =
      (c.pos.1 + c.pos.2 + (horizontal c.dir).toNat) % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (run c (t+1)).pos = (run c t).pos + vec (run c (t+1)).dir := rfl
    rw [← ih,e,next_dir]
    cases (run c t).dir <;> cases read c t <;>
      simp [turn,left,right,vec,horizontal] <;> omega

include h
theorem mate_axis (w : Word) : horizontal (hd x (w*star)) = horizontal (hd x w) := by
  obtain ⟨i,a,b,c⟩ := ((h.partner_site w).and ((h.direction w).and
    (h.direction (w*star)))).exists
  have p := (checker (A (h.n i)).c (h.time i (w*star))).trans
    (checker (A (h.n i)).c (h.time i w)).symm
  unfold state at a b c
  rw [a,b,c] at p
  cases a₁ : horizontal (hd x w) <;> cases b₁ : horizontal (hd x (w*star)) <;>
    simp [a₁,b₁] at p ⊢ <;> omega

theorem next (w : Word) : hd x (w*tick) = turn (x (w,.black)) (hd x w) := by
  obtain ⟨i,a,b,c,d⟩ := ((h.tick_time w).and ((h.direction w).and
    ((h.direction (w*tick)).and (h.color w)))).exists
  rw [← c,← d,← b]
  unfold state
  rw [a,next_dir]

def calls (h : Replay A x) : Calls Word where
  pos := pos x
  dir := hd x
  color := fun w => x (w,.black)
  prev w := w*tick⁻¹
  next w := w*tick
  mate w := w*star
  incoming w := by simpa using h.step_eq (w*tick⁻¹)
  outgoing w := by rw [h.step_eq,h.next]
  mate_pos := h.mate_pos
  mate_axis := h.mate_axis
  mate_color := h.mate_color

theorem site_diff (u v : Word) : ∀ᶠ i in atTop,
    (h.vert i u).site - (h.vert i v).site = pos x u - pos x v := by
  filter_upwards [h.at_vertex u,h.at_vertex v,h.position u,h.position v] with i a b c d
  rw [← a.2,← b.2,c,d,add_sub_add_right_eq_sub]

theorem near (u v : Word) (a : h.role u < min (h.role v) (h.role (v*star)))
    (b : h.role v ≠ h.role (v*star))
    (c : max (h.role v) (h.role (v*star)) < h.role (u*star))
    (e : (pos x v).1 = (pos x u).1) : ((pos x u).2 - (pos x v).2).natAbs ≤ D := by
  have use (w : Word) (pw : pos x w = pos x v) (p : h.role u < h.role w)
      (q : h.role w < h.role (w*star)) (r : h.role (w*star) < h.role (u*star)) :
      ((pos x u).2 - (pos x v).2).natAbs ≤ D := by
    have acts : ∀ᶠ i in atTop,
        (h.vert i u).w + L ≤ (h.vert i w).w ∧
        (h.vert i w).w + L ≤ (h.vert i w).r ∧
        (h.vert i w).r + L ≤ (h.vert i u).r := by
      filter_upwards [h.outgoing u ((h.less _ _).mp (p.trans (q.trans r))),
        h.outgoing w ((h.less _ _).mp q),h.far_time _ _ ((h.less _ _).mp p) L,
        h.far_time _ _ ((h.less _ _).mp q) L,h.far_time _ _ ((h.less _ _).mp r) L]
        with i i₁ i₂ i₃ i₄ i₅
      omega
    obtain ⟨i,d,f,g,t⟩ := ((h.site_diff u w).and ((h.at_vertex u).and
      ((h.at_vertex w).and acts))).exists
    rw [pw] at d
    have dx := congrArg Prod.fst d
    have dy := congrArg Prod.snd d
    simp only [Prod.fst_sub,Prod.snd_sub] at dx dy
    by_contra! far
    exact (A (h.n i)).free (line_pair.mpr ⟨_,f.1,_,g.1,Or.inl (by omega),
      by unfold sep;omega,t⟩)
  obtain ⟨a1,a2⟩ := lt_min_iff.mp a
  obtain ⟨c1,c2⟩ := max_lt_iff.mp c
  rcases lt_or_gt_of_ne b with d|d
  · exact use v rfl a1 d c2
  · exact use _ (h.mate_pos v) a2 (by rwa [h.double]) (by rwa [h.double])

end Replay
end
end Langton.F63.B91
