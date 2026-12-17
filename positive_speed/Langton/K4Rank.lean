import Langton.B92Base

/-! Consequences of the stationary replay's priority rule at four ranks.
A handoff is witnessed by the actual mate operation on the replay.
The claims below concern role order, with no assumption of periodicity. -/

namespace Langton.F63.B92.Replay

variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)

/-- A witness is taken at the earlier end. There can be multiple ranks
represented in the family, so we keep the rank of this particular call. -/
def Handoff (a b : h.Role) (q : ℕ) : Prop :=
  a < b ∧ ∃ w : Word, h.role w = a ∧ h.role (w*star) = b ∧ x (w,.rank q) = true

private theorem compare_handoffs (p : h.Priority) {a b c d : h.Role} {q r : ℕ}
    (f : h.Handoff a b q) (g : h.Handoff c d r)
    (ac : a ≤ c) (cb : c ≤ b) (bd : b ≤ d) (ne : a < c ∨ b < d) : q < r := by
  obtain ⟨ab,w,l,u,v⟩ := f
  obtain ⟨cd,z,m,n,o⟩ := g
  apply p w z _ _ v o <;> simp only [l,u,m,n]
  · exact ac
  · exact cb
  · exact bd
  · exact ab
  · exact cd
  · exact ne

/-- Three actual handoffs at a cut between b and c have strictly ordered ranks. -/
theorem four_ranks (p : h.Priority) {a b c d : h.Role} {q r s : ℕ}
    (ab : h.Handoff a b q) (ad : h.Handoff a d r) (cd : h.Handoff c d s)
    (bc : b < c) : q < r ∧ r < s := by
  have bd := bc.trans cd.1
  have ac := ab.1.trans bc
  exact ⟨h.compare_handoffs p ab ad le_rfl ab.1.le bd.le (.inr bd),
    h.compare_handoffs p ad cd ac.le cd.1.le le_rfl (.inl ac)⟩

/-- The long edge's donor must be a pure source or its buyer a pure sink.
A further incoming and outgoing handoff together would require five ranks. -/
theorem direct_four (p : h.Priority) {a b c d : h.Role} {q r s : ℕ}
    (ab : h.Handoff a b q) (ad : h.Handoff a d r) (cd : h.Handoff c d s)
    (bc : b < c) :
    (∀ w, h.role w = a → a ≤ h.role (w*star)) ∨
    (∀ w, h.role w = d → h.role (w*star) ≤ d) := by
  obtain ⟨qr,rs⟩ := h.four_ranks p ab ad cd bc
  by_cases src : ∀ w, h.role w = a → a ≤ h.role (w*star)
  · exact .inl src
  right
  push_neg at src
  obtain ⟨w,wa,lt⟩ := src
  obtain ⟨i,_,iw⟩ := h.rank_exists (w*star)
  have ia : h.Handoff (h.role (w*star)) a i := ⟨lt,w*star,rfl,(h.double w).trans wa,iw⟩
  have iq := h.compare_handoffs p ia ab lt.le le_rfl ab.1.le (.inl lt)
  intro z zd
  by_contra! dz
  obtain ⟨j,hj,jz⟩ := h.rank_exists z
  have dj : h.Handoff d (h.role (z*star)) j := ⟨dz,z,zd,rfl,jz⟩
  have sj := h.compare_handoffs p cd dj cd.1.le le_rfl dz.le (.inr dz)
  omega

/-- Neighbors from actual rank-one or rank-two occurrences in either direction. -/
def Middle (a b : h.Role) : Prop :=
  ∃ q : Fin 2, h.Handoff (min a b) (max a b) (q.val + 1)

/-- Middle-rank neighbors inject into two slots, including across directions. -/
theorem middle_injection (p : h.Priority) (a : h.Role) :
    ∃ f : {b // h.Middle a b} → Fin 2, Function.Injective f := by
  classical
  choose f hf using (fun b : {b // h.Middle a b} => b.property)
  have mono : StrictMono f := by
    intro b d bd
    have lt : b.val < d.val := bd
    have step := h.compare_handoffs p (hf b) (hf d)
      (min_le_min_left a lt.le) ((min_le_left _ _).trans (le_max_left _ _))
      (max_le_max_left a lt.le)
    have ne : min a b.val < min a d.val ∨ max a b.val < max a d.val := by
      rcases lt_or_ge b.val a with ba|ab
      · left
        rw [min_eq_right ba.le]
        exact lt_min ba lt
      · right
        rw [max_eq_right ab]
        exact lt.trans_le (le_max_right _ _)
    exact Nat.lt_of_succ_lt_succ (step ne)
  exact ⟨f,mono.injective⟩

theorem middle_degree (p : h.Priority) (a : h.Role) :
    Nat.card {b // h.Middle a b} ≤ 2 := by
  obtain ⟨f,inj⟩ := h.middle_injection p a
  simpa using Nat.card_le_card_of_injective f inj


end Langton.F63.B92.Replay
