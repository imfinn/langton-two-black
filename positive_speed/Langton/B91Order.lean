import Langton.B91Native

/-! Roles are identified by their strict chronological lower sets.
Equality is exactly bounded calendar difference. -/
namespace Langton.F63.B91
open Filter Finset
noncomputable section
open Classical
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}
namespace Replay
variable (h : Replay A x)

include h

theorem not_far (u : Word) : ¬Far x u u := by
  intro f
  obtain ⟨i,p⟩ := (h.far_time _ _ f 1).exists
  omega

theorem far_not (u v w : Word) (a : Far x u v) (b : ¬Far x w v) : Far x u w := by
  unfold Far at b
  push_neg at b
  obtain ⟨m,d⟩ := b
  intro n
  obtain ⟨i,p,q,r⟩ := ((h.gap w v m).and ((h.far_time _ _ a (n+m)).and (h.gap u w n))).exists
  have := mt p.mpr d
  exact r.mpr (by omega)

omit h in
def lower (x : Film) (u : Word) : Set Word := {v | Far x v u}

def Role (_h : Replay A x) := Set.range (lower x)

def role (h : Replay A x) (u : Word) : h.Role := ⟨lower x u,u,rfl⟩

theorem surj : Function.Surjective h.role := by
  rintro ⟨s,u,rfl⟩
  exact ⟨u,rfl⟩

theorem lower_iff (u v : Word) : lower x u ⊆ lower x v ↔ ¬ Far x v u := by
  exact ⟨fun p f => h.not_far v (p f), fun b _ a => h.far_not _ _ _ a b⟩

instance order (h : Replay A x) : LinearOrder h.Role where
  toPartialOrder := inferInstanceAs (PartialOrder (Set.range (lower x)))
  le_total := by
    intro a b
    obtain ⟨u,rfl⟩ := h.surj a
    obtain ⟨v,rfl⟩ := h.surj b
    change lower x u ⊆ lower x v ∨ lower x v ⊆ lower x u
    rw [h.lower_iff,h.lower_iff]
    by_cases f : Far x v u
    · right
      intro g
      obtain ⟨i,p,q⟩ := ((h.far_time _ _ f 1).and (h.far_time _ _ g 1)).exists
      omega
    · exact Or.inl f
  toDecidableLE := Classical.decRel _

theorem less (u v : Word) : h.role u < h.role v ↔ Far x u v := by
  rw [←not_le]
  change ¬ lower x v ⊆ lower x u ↔ _
  rw [h.lower_iff,not_not]

theorem same (u v : Word) : h.role u = h.role v ↔ Same x u v := by
  rw [Same,← h.less,← h.less,not_lt,not_lt, and_comm,le_antisymm_iff]

theorem zrole (w : Word) (z : ℤ) : h.role (w*tick^z) = h.role w :=
  ((h.same _ _).mpr ((h.same_iff _ _).mpr ⟨z,h.ztime w z⟩)).symm

theorem nrole (w : Word) (n : ℕ) : h.role (w*tick^n) = h.role w := by
  simpa using h.zrole w n

theorem prole (w : Word) (n : ℕ) : h.role (w*(tick^n)⁻¹) = h.role w := by
  simpa using h.zrole w (-(n:ℤ))

theorem double (w : Word) : h.role (w*star*star) = h.role w := by
  apply (h.same _ _).mpr
  exact (h.same_iff _ _).mpr ⟨0,by simp [h.twice]⟩

theorem role_pos (u v : Word) (e : h.role u = h.role v) :
    ∃ z : ℤ, pos x v = pos x (u*tick^z) := by
  obtain ⟨z,d⟩ := (h.same_iff _ _).mp ((h.same _ _).mp e)
  obtain ⟨i,p,q,a,b⟩ := (d.and ((h.ztime u z).and ((h.position v).and
    (h.position (u*tick^z))))).exists
  have eq : h.time i v = h.time i (u*tick^z) := by omega
  unfold state at a b
  rw [eq,b] at a
  exact ⟨z,(add_right_cancel a).symm⟩

end Replay
end
end Langton.F63.B91
