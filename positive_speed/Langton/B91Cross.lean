import Langton.B91Calls
import Langton.B91Marks

/-! The rank rule is used only on two actual arrows realized together. -/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)


def Before (h : Replay A x) (u v : Word) := ∀ᶠ i in atTop, h.time i u < h.time i v

theorem before {u v : Word} (e : h.role u < h.role v) : h.Before u v :=
  h.far_time _ _ ((h.less _ _).mp e) 1

include h
theorem rank_star (w : Word) (j : ℕ) (r : x (w,.rank j) = true) :
    x (w*star,.rank j) = true := by
  obtain ⟨i,a,b,c⟩ := ((h.good w).and ((h.rank w r).and
    (h.agrees (w*star) (.rank j)))).exists
  rw [← c]
  simp only [Recording.root,Recording.asks,decide_eq_true_eq]
  change (A (h.n i)).ρ ((A (h.n i)).vertex (h.idx i (w*star))) = j
  rw [h.star_time,((A (h.n i)).partner_spec _ a.1).2]
  exact b

theorem cross {u v : Word} {j l : ℕ} (r : x (u,.rank j) = true) (s : x (v,.rank l) = true)
    (p : h.role u < h.role (u*star)) (q : h.role v < h.role (v*star))
    (a : h.Before u v) (b : h.Before v (u*star)) (c : h.Before (u*star) (v*star))
    (d : R < ((pos x u).1 - (pos x v).1).natAbs) : j < l := by
  have test : ∀ᶠ i in atTop, Arrow R (h.vert i u) (h.vert i v) := by
    filter_upwards [h.outgoing u ((h.less _ _).mp p),h.outgoing v ((h.less _ _).mp q),
        h.site_diff u v,a,b,c] with i e f g a' b' c'
    have dx := congrArg Prod.fst g
    simp only [Prod.fst_sub] at dx
    unfold Arrow
    omega
  obtain ⟨i,g,t,z,m,n⟩ := (test.and ((h.rank u r).and ((h.rank v s).and
    ((h.at_vertex u).and (h.at_vertex v))))).exists
  rw [← t,← z]
  exact (A (h.n i)).ranked.2 _ m.1 _ n.1 g

theorem separate (esc : Escapes x) (w : Word) (ne : h.role w ≠ h.role (w*star))
    (z : ℤ) : ∀ᶠ i : ℕ in atTop,
      R < (z - (pos x (w*tick^i)).1).natAbs ∧ R < (z - (pos x (w*(tick^i)⁻¹)).1).natAbs := by
  have ext : ∃ b, External x w b := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨false,(h.less _ _).mp e⟩
    · exact ⟨true,(h.less _ _).mp e⟩
  obtain ⟨b,e⟩ := ext
  rcases esc w b e true with ⟨f,g⟩|⟨f,g⟩
  · filter_upwards [f.eventually (eventually_ge_atTop (z+R+1)),
        g.eventually (eventually_le_atBot (z-R-1))] with i p q
    simp only [axis,ite_true] at p q
    omega
  · filter_upwards [g.eventually (eventually_ge_atTop (z+R+1)),
        f.eventually (eventually_le_atBot (z-R-1))] with i p q
    simp only [axis,ite_true] at p q
    omega

theorem time_margin (w u : Word) (e : h.role w = h.role u) :
    ∀ᶠ n : ℕ in atTop, h.Before u (w*tick^n) ∧ h.Before (w*(tick^n)⁻¹) u := by
  obtain ⟨z,t⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e)
  filter_upwards [eventually_ge_atTop (z.natAbs+1)] with n b
  have f := h.ztime w n
  have g := h.ztime w (-(n:ℤ))
  rw [zpow_natCast] at f
  rw [zpow_neg,zpow_natCast] at g
  constructor <;> unfold Before <;> filter_upwards [t,f,g] with i a c d <;> omega

end Replay
end
end Langton.F63.B91
