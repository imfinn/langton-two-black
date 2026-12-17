import Langton.B91Calls
import Langton.B91Cover
import Langton.B91Quadrant

/-! B91 §§2–3. Family priorities give finite degrees and finite closed
intervals for every subgraph that fails to straddle a prescribed span. -/

namespace Langton.F63.B91.Replay

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

/-- A priority comparison of two distinct families includes the cases
of a shared source, a shared target and a shared intermediate role. -/
def Priority :=
  ∀ u v : Word, ∀ j l : ℕ, x (u,.rank j) = true → x (v,.rank l) = true →
    h.role u ≤ h.role v → h.role v ≤ h.role (u*star) →
    h.role (u*star) ≤ h.role (v*star) → h.role u < h.role (u*star) →
    h.role v < h.role (v*star) →
    (h.role u < h.role v ∨ h.role (u*star) < h.role (v*star)) → j < l

private def Link (a b : h.Role) : Prop :=
  a < b ∧ ∃ w, h.role w = a ∧ h.role (w*star) = b

/-- Choose a representative at the earlier endpoint of each family.
The priority hypothesis applies to any such choice. -/
private theorem priorities (p : h.Priority) :
    ∃ q : h.Role → h.Role → ℕ, (∀ a b, h.Link a b → q a b < k) ∧
      ∀ a b u v, h.Link a b → h.Link u v → a ≤ u → u ≤ b → b ≤ v →
        (a < u ∨ b < v) → q a b < q u v := by
  classical
  have ex (a b : h.Role) : ∃ j, h.Link a b →
      j < k ∧ ∃ w, h.role w = a ∧ h.role (w*star) = b ∧ x (w,.rank j) = true := by
    by_cases e : h.Link a b
    · obtain ⟨w,l,r⟩ := e.2
      obtain ⟨j,lt,rank⟩ := h.rank_exists w
      exact ⟨j,fun _ => ⟨lt,w,l,r,rank⟩⟩
    · exact ⟨0,fun e' => (e e').elim⟩
  choose q spec using ex
  refine ⟨q,fun a b e => (spec a b e).1,?_⟩
  intro a b u v e g au ub bv strict
  obtain ⟨i,ri,si,rank⟩ := (spec a b e).2
  obtain ⟨j,rj,sj,rank'⟩ := (spec u v g).2
  apply p i j _ _ rank rank' <;> simp only [ri,si,rj,sj]
  · exact au
  · exact ub
  · exact bv
  · exact e.1
  · exact g.1
  · exact strict

/-- For the neighbors of a fixed role, read the family rank at the
earlier endpoint. The resulting map is strictly increasing, including
when one family arrives and the other leaves. -/
private theorem finite_neighbors (p : h.Priority) (a : h.Role) :
    {b | h.Link a b ∨ h.Link b a}.Finite := by
  obtain ⟨q,small,pr⟩ := h.priorities p
  let S := {b | h.Link a b ∨ h.Link b a}
  let r (b : h.Role) := q (min a b) (max a b)
  have edge (b) (hb : b ∈ S) : h.Link (min a b) (max a b) := by
    rcases hb with e|e
    · rwa [min_eq_left e.1.le,max_eq_right e.1.le]
    · rwa [min_eq_right e.1.le,max_eq_left e.1.le]
  have mono : StrictMonoOn r S := by
    intro b hb d hd bd
    apply pr _ _ _ _ (edge b hb) (edge d hd)
      (min_le_min_left a bd.le) ((min_le_left _ _).trans (le_max_left _ _))
      (max_le_max_left a bd.le)
    rcases lt_or_ge b a with ba|ab
    · left
      rw [min_eq_right ba.le]
      exact lt_min ba bd
    · right
      rw [max_eq_right ab]
      exact bd.trans_le (le_max_right _ _)
  let f (b : S) : Fin k := ⟨r b,small _ _ (edge b b.property)⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f (fun u v eq =>
    Subtype.ext (mono.injOn u.property v.property (congrArg Fin.val eq))))

/-- Partners of all calls of one given role lie in a bounded interval.
No common bound over the different roles is needed. -/
theorem degree (p : h.Priority) (ref : h.Role) :
    ∃ l r, ∀ i, h.role i = ref → l ≤ h.role (i*star) ∧ h.role (i*star) ≤ r := by
  haveI : Nonempty h.Role := ⟨ref⟩
  have fin := (h.finite_neighbors p ref).insert ref
  obtain ⟨l,lo⟩ := fin.bddBelow
  obtain ⟨r,hi⟩ := fin.bddAbove
  refine ⟨l,r,?_⟩
  intro i eq
  have mem : h.role (i*star) ∈ insert ref {b | h.Link ref b ∨ h.Link b ref} := by
    rcases lt_trichotomy ref (h.role (i*star)) with lt|e|gt
    · exact Or.inr (Or.inl ⟨lt,i,eq,rfl⟩)
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr ⟨gt,i*star,rfl,(h.double i).trans eq⟩)
  exact ⟨lo mem,hi mem⟩

/-- Apply the finite closed interval theorem to any selected subfamily
that does not extend across a given span. -/
theorem cover [LocallyFiniteOrder h.Role] (p : h.Priority) : QuadCover h.calls h.role := by
  intro E edges blocked t
  have sub (a b) (e : E a b) : h.Link a b := edges a b e
  obtain ⟨q,small,pr⟩ := h.priorities p
  apply finite_closed (E:=E) (q:=q) (k:=k) _ _ _ blocked t
  · intro a
    exact (h.finite_neighbors p a).subset (fun b e => Or.imp (sub a b) (sub b a) e)
  · exact fun a b e => ⟨(sub a b e).1,small _ _ (sub a b e)⟩
  · exact fun a b u v e g au ub bv =>
      pr _ _ _ _ (sub a b e) (sub u v g) au.le ub bv.le (Or.inl au)

end Langton.F63.B91.Replay
