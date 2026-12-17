import Langton.K4Axis
import Langton.K4Rank

/-! # Extreme handoffs use just two transverse bands per role -/
namespace Langton.F63.B92.Replay
open K4 Finset Filter
variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)

def Ports (a b : h.Role) (j : ℕ) := h.Handoff (min a b) (max a b) j

theorem port (w : Word) (ext : h.role w ≠ h.role (w*star)) {j : ℕ}
    (rk : x (w,.rank j) = true) : h.Ports (h.role w) (h.role (w*star)) j := by
  unfold Ports
  rcases lt_or_gt_of_ne ext with e|e
  · rw [min_eq_left e.le,max_eq_right e.le]
    exact ⟨e,w,rfl,rfl,rk⟩
  · rw [min_eq_right e.le,max_eq_left e.le]
    exact ⟨e,w*star,rfl,h.double _,h.rank_star _ _ rk⟩

theorem port_unique (pr : h.Priority) {a b c : h.Role} {j : ℕ}
    (ab : h.Ports a b j) (ac : h.Ports a c j) : b = c := by
  suffices step : ∀ b c : h.Role, h.Ports a b j → h.Ports a c j → ¬ b < c from
    le_antisymm (le_of_not_gt (step c b ac ab)) (le_of_not_gt (step b c ab ac))
  rintro b c ⟨l,w,u,v,r⟩ ⟨m,z,y,t,s⟩ lt
  have ne : min a b < min a c ∨ max a b < max a c := by
    rcases lt_or_ge b a with ba|ba
    · rw [min_eq_right ba.le]
      exact .inl (lt_min ba lt)
    · rw [max_eq_right ba]
      exact .inr (lt.trans_le (le_max_right _ _))
  apply (lt_irrefl j)
  apply pr w z j j r s <;> simp only [u,v,y,t]
  · exact min_le_min_left a lt.le
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact max_le_max_left a lt.le
  · exact l
  · exact m
  · exact ne

theorem pure_start (pr : h.Priority) {a b : h.Role} (e : h.Handoff a b 0) : h.Source a := by
  obtain ⟨l,w,u,v,r⟩ := e
  intro t eq
  by_contra! lt
  have f := (h.double t).trans eq
  obtain ⟨q,_,s⟩ := h.rank_exists (t*star)
  have := pr (t*star) w q 0 s r (lt.le.trans u.ge) (u.trans f.symm).le
    (f.le.trans (l.le.trans v.ge)) (lt.trans_eq f.symm)
    (u.trans_lt (l.trans_eq v.symm)) (.inl (lt.trans_eq u.symm))
  omega

theorem pure_end (pr : h.Priority) {a b : h.Role} (e : h.Handoff a b 3) :
    ∀ t, h.role t = b → h.role (t*star) ≤ h.role t := by
  obtain ⟨l,w,u,v,r⟩ := e
  intro t eq
  by_contra! lt
  obtain ⟨q,m,s⟩ := h.rank_exists t
  have := pr w t 3 q r s (u.le.trans (l.le.trans eq.ge)) (eq.trans v.symm).le
    ((v.trans eq.symm).le.trans lt.le) (u.trans_lt (l.trans_eq v.symm)) lt
    (.inr ((v.trans eq.symm).trans_lt lt))
  omega

def InverseBound : Prop :=
  ∀ w : Word, (∀ t, h.role t = h.role w → h.role (t*star) ≤ h.role t) →
    ∃ p : ℕ, 0 < p ∧ p ≤ Q R 4 ∧ ∃ e : Point, Moves x w p e

def BandCover (N : Point →+ ℤ) (W : ℕ) (bands : h.Role → Finset ℤ) : Prop :=
  ∀ w, h.role w ≠ h.role (w*star) → ∀ j, x (w,.rank j) = true → j=0 ∨ j=3 →
    ∃ b ∈ bands (h.role w), (N (pos x w) - b).natAbs ≤ W

theorem extreme_bands (pr : h.Priority) (esc : Escapes x) (inv : h.InverseBound)
    {v : Point} (axis : ∀ w p, 0 < p → ∀ e, Moves x w p e → normal v e = 0) :
    ∃ bands : h.Role → Finset ℤ, (∀ a, (bands a).card ≤ 2) ∧
      h.BandCover (normal v) (slopeSize v * Q R 4) bands := by
  classical
  have band (a : h.Role) (j : ℕ) : ∃ b : ℤ, ∀ w : Word,
      h.role w = a → h.role w ≠ h.role (w*star) → x (w,.rank j) = true →
      j=0 ∨ j=3 → (normal v (pos x w) - b).natAbs ≤ slopeSize v * Q R 4 := by
    by_cases ex : ∃ c, h.Ports a c j
    · obtain ⟨c,edge⟩ := ex
      let endpt := if j=0 then min a c else max a c
      obtain ⟨u,hu⟩ := h.surj endpt
      refine ⟨normal v (pos x u),?_⟩
      intro w ew ext rk hj
      have ec : h.role (w*star) = c := h.port_unique pr (ew ▸ h.port w ext rk) edge
      obtain ⟨p,hp,small,e,move⟩ :
          ∃ p : ℕ, 0 < p ∧ p ≤ Q R 4 ∧ ∃ e, Moves x u p e := by
        rcases hj with rfl|rfl
        · have src : h.Source (h.role u) := by rw [hu]; exact h.pure_start pr edge
          obtain ⟨U,l,cp⟩ := h.motion esc u src
          exact ⟨U.P,U.positive,l,U.drift,copied_moves cp⟩
        · apply inv u
          intro t ht
          exact h.pure_end pr edge t (ht.trans hu)
      have side : endpt = a ∨ endpt = c := by
        unfold endpt
        split
        · exact min_choice _ _
        · exact max_choice _ _
      apply le_trans _ (Nat.mul_le_mul_left _ small)
      rcases side with l|r
      · exact h.bounded_normal hp move (axis _ _ hp _ move) (ew.trans (hu.trans l).symm)
      · rw [← h.mate_pos w]
        exact h.bounded_normal hp move (axis _ _ hp _ move) (ec.trans (hu.trans r).symm)
    · refine ⟨0,?_⟩
      intro w eq ext rk _
      exact (ex ⟨_,eq ▸ h.port w ext rk⟩).elim
  choose center fit using band
  refine ⟨fun a => {center a 0,center a 3},fun a => ?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · intro w ext j rk hj
    exact ⟨center _ j,by rcases hj with rfl|rfl <;> simp,fit _ j w rfl ext rk hj⟩
end Langton.F63.B92.Replay
