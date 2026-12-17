import Langton.F63Pieces

/-! C72. Joining adjacent pieces adds their two interruption counts. -/
namespace Langton.F63.Traffic
open Finset

namespace Cut
variable {c : State} {x y : ℤ} {W n a b d e f u v : ℕ}

theorem mono (p : Cut c x y W n a b e u) (ef : e ≤ f) (uv : u ≤ v) :
    Cut c x y W n a b f v := by
  obtain ⟨s,r,m,h,i,j⟩ := p
  exact ⟨s,r,m,h,i.trans ef,j.trans uv⟩

theorem empty (c : State) (x y : ℤ) (W n a : ℕ) : Cut c x y W n a a 0 0 := by
  exact ⟨∅,∅,∅,⟨by simp,by simp,by simp,by simp,by intros;omega,by simp⟩,by simp⟩

theorem event (ab : a ≤ b)
    (same : ∀ i, a ≤ i → i < b → tileAt c x n a = tileAt c x n i) :
    Cut c x y W n a b 1 (b-a) := by
  rcases ab.eq_or_lt with rfl|lt
  · exact (empty _ _ _ _ _ _).mono (by omega) (by omega)
  refine ⟨∅,{a},Ico a b,⟨by simp,by simp,?_,Subset.rfl,?_,?_⟩,by simp,by simp⟩
  · exact singleton_subset_iff.mpr (mem_Ico.mpr ⟨le_rfl,lt⟩)
  · exact fun t l r _ => .inr (mem_Ico.mpr ⟨l,r⟩)
  · intro t i
    obtain ⟨l,r⟩ := mem_Ico.mp i
    exact ⟨a,by simp,l,same _ l r,by simp⟩

theorem add (ab : a ≤ b) (bd : b ≤ d) (hn : 0 < n)
    (p : Cut c x y W n a b e u) (q : Cut c x y W n b d f v) :
    Cut c x y W n a d (e+f) (u+v) := by
  obtain ⟨S,E,U,h,ec,uc⟩ := p
  obtain ⟨A,F,V,z,fc,vc⟩ := q
  refine ⟨S ∪ A,E ∪ F,U ∪ V,?_,(card_union_le _ _).trans (Nat.add_le_add ec fc),
    (card_union_le _ _).trans (Nat.add_le_add uc vc)⟩
  constructor
  · intro t i
    rcases mem_union.mp i with j|j
    · obtain ⟨l,r,w⟩ := h.valid _ j
      exact ⟨l,r.trans bd,w⟩
    · obtain ⟨l,r,w⟩ := z.valid _ j
      exact ⟨ab.trans l,r,w⟩
  · intro t i s j lt
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
    · exact h.space t i s j lt
    · exact (h.valid t i).2.1.trans (z.valid s j).1
    · have := (h.valid s j).2.1
      have := (z.valid t i).1
      omega
    · exact z.space t i s j lt
  · exact union_subset (h.events.trans (Ico_subset_Ico le_rfl bd))
      (z.events.trans (Ico_subset_Ico ab le_rfl))
  · exact union_subset (h.extra.trans (Ico_subset_Ico le_rfl bd))
      (z.extra.trans (Ico_subset_Ico ab le_rfl))
  · intro t l r hit
    rcases lt_or_ge t b with m|m
    · rcases h.cover t l m hit with ⟨s,j,w⟩|j
      · exact .inl ⟨s,mem_union_left _ j,w⟩
      · exact .inr (mem_union_left _ j)
    · rcases z.cover t m r hit with ⟨s,j,w⟩|j
      · exact .inl ⟨s,mem_union_right _ j,w⟩
      · exact .inr (mem_union_right _ j)
  · intro t i
    rcases mem_union.mp i with i|i
    · obtain ⟨r,j,l,eq,p⟩ := h.paid _ i
      refine ⟨r,mem_union_left _ j,l,eq,?_⟩
      intro s w
      rcases mem_union.mp w with w|w
      · exact p s w
      · exact .inr ((mem_Ico.mp (h.extra i)).2.trans_le (z.valid _ w).1)
    · obtain ⟨r,j,l,eq,p⟩ := z.paid _ i
      refine ⟨r,mem_union_right _ j,l,eq,?_⟩
      intro s w
      rcases mem_union.mp w with w|w
      · have := (h.valid _ w).2.1
        have := (mem_Ico.mp (z.events j)).1
        exact .inl (by omega)
      · exact p s w

end Cut
end Langton.F63.Traffic
