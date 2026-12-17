import Langton.B91Order

/-!
# B91 §2 and B86 §3. Intervals in the calendar order are finite

A bounded count of intervening same-column calls transfers to a bound
on the number of intervening roles if each such role hits that column.
Only finitely many comparisons are needed at a time. A word path then
propagates finiteness to the interval between any two roles.
-/

namespace Langton.F63.B91.Replay
open Filter Finset

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

include h

/-- In one sufficiently late observation we see all the distinct dates
strictly between the two endpoints, contradicting the false heavy bit. -/
theorem fewer_contacts {w : Word} (out : Far x w (w*star))
    {N : ℕ} (light : x (w,.heavy true N) = false)
    (f : Fin N → Word)
    (inside : ∀ j, Far x w (f j) ∧ Far x (f j) (w*star) ∧ (pos x (f j)).1 = (pos x w).1)
    (apart : ∀ a b, a ≠ b → Far x (f a) (f b) ∨ Far x (f b) (f a)) : False := by
  have occurrence (j : Fin N) : ∀ᶠ i in atTop,
      h.time i (f j) ∈ lineDates (A (h.n i)).c (A (h.n i)).T true (h.vert i w) := by
    obtain ⟨early,late,col⟩ := inside j
    filter_upwards [h.far_time _ _ early 1,h.far_time _ _ late 1,h.outgoing _ out,
      h.position (f j),h.position w,h.at_vertex w] with i p q edge a b v
    refine mem_filter.mpr ⟨mem_range.mpr (h.idx i (f j)).isLt,by omega,by omega,?_⟩
    change (h.vert i w).site.1 = (h.state i (f j)).pos.1
    rw [← v.2,a,b,Prod.fst_add,Prod.fst_add,col]
  have different (a b : Fin N) : ∀ᶠ i in atTop,
      h.time i (f a) = h.time i (f b) → a = b := by
    by_cases e : a = b
    · exact Eventually.of_forall (fun _ _ => e)
    rcases apart a b e with ab|ba
    · filter_upwards [h.far_time _ _ ab 1] with i lt
      omega
    · filter_upwards [h.far_time _ _ ba 1] with i lt
      omega
  have all := eventually_all.mpr (fun a => eventually_all.mpr (different a))
  obtain ⟨i,seen,inj,bit⟩ := ((eventually_all.mpr occurrence).and
    (all.and (h.agrees w (.heavy true N)))).exists
  have small : (lineDates (A (h.n i)).c (A (h.n i)).T true (h.vert i w)).card < N := by
    rw [light] at bit
    simpa [Recording.root,Recording.asks,vert,idx] using bit
  have count := card_le_card_of_injOn (s:=univ) (fun j => h.time i (f j))
    (fun j _ => seen j) (fun a _ b _ => inj a b)
  rw [card_univ,Fintype.card_fin] at count
  exact not_le_of_gt small count

variable (contact : ∀ w z, ∃ v, Same x w v ∧ (pos x v).1 = z)
include contact

/-- Pick one same-column date in each intervening role. -/
theorem finite_between (w : Word) (out : h.role w < h.role (w*star)) :
    (Set.Ioo (h.role w) (h.role (w*star))).Finite := by
  classical
  have edge := (h.less _ _).mp out
  obtain ⟨N,light⟩ := h.bounded w true (h.white w edge)
  by_contra infinite
  let g := Set.Infinite.natEmbedding _ infinite
  have ex (i : Fin N) : ∃ v, h.role v = (g i).val ∧ (pos x v).1 = (pos x w).1 := by
    obtain ⟨u,hu⟩ := h.surj (g i).val
    obtain ⟨v,same,col⟩ := contact u (pos x w).1
    exact ⟨v,((h.same u v).mpr same).symm.trans hu,col⟩
  choose f spec using ex
  apply h.fewer_contacts edge light f
  · intro i
    rw [← h.less,← h.less,(spec i).1]
    exact ⟨(g i).property.1,(g i).property.2,(spec i).2⟩
  · intro a b ne
    rw [← h.less,← h.less,(spec a).1,(spec b).1]
    exact lt_or_gt_of_ne (fun eq => ne (Fin.ext (g.injective (Subtype.ext eq))))

private theorem finite_star_forward (w : Word) (out : h.role w < h.role (w*star)) :
    (Set.Icc (h.role w) (h.role (w*star))).Finite := by
  have mid := h.finite_between contact w out
  refine ((mid.insert (h.role (w*star))).insert (h.role w)).subset ?_
  rintro t ⟨l,r⟩
  rcases l.eq_or_lt with a|a
  · exact Or.inl a.symm
  rcases r.eq_or_lt with b|b
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨a,b⟩)

theorem finite_star (w : Word) : (Set.uIcc (h.role w) (h.role (w*star))).Finite := by
  rcases lt_trichotomy (h.role w) (h.role (w*star)) with lt|eq|gt
  · rw [Set.uIcc_of_le lt.le]
    exact h.finite_star_forward contact w lt
  · rw [eq,Set.uIcc_self]
    exact Set.finite_singleton _
  · rw [Set.uIcc_comm,Set.uIcc_of_le gt.le]
    have turn := h.finite_star_forward contact (w*star) (by rw [h.double]; exact gt)
    rwa [h.double] at turn

/-- A finite path of generator words covers the entire interval between
its endpoints by the union of the intervals of its successive steps. -/
private theorem finite_walk (v : Word) : ∀ u,
    (Set.uIcc (h.role u) (h.role (u*v))).Finite := by
  induction v using FreeGroup.induction_on with
  | C1 =>
    intro u
    simp
  | Cp b =>
    intro u
    cases b
    · change (Set.uIcc (h.role u) (h.role (u*tick))).Finite
      have eq : h.role (u*tick) = h.role u := by simpa using h.zrole u 1
      simp [eq]
    · exact h.finite_star contact u
  | Ci b ih =>
    intro u
    have back := ih (u*(pure b : Word)⁻¹)
    rw [Set.uIcc_comm] at back
    simpa only [inv_mul_cancel_right] using back
  | Cm v w left right =>
    intro u
    rw [← mul_assoc]
    exact ((left u).union (right (u*v))).subset Set.uIcc_subset_uIcc_union_uIcc

theorem local_finite (u v : Word) : (Set.Icc (h.role u) (h.role v)).Finite := by
  have line := h.finite_walk contact (u⁻¹*v) u
  rw [mul_inv_cancel_left] at line
  exact line.subset Set.Icc_subset_uIcc

theorem finite_Icc (a b : h.Role) : (Set.Icc a b).Finite := by
  obtain ⟨u,rfl⟩ := h.surj a
  obtain ⟨v,rfl⟩ := h.surj b
  exact h.local_finite contact u v

end Langton.F63.B91.Replay
