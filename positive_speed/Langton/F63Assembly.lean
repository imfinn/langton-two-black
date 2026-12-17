import Langton.F63Concat

/-! # C72. Summing the flat decomposition over maximal visits

A cut through a visit at either end of the recording costs one visit.
A gap outside the rectangle costs nothing. In the final count a traversal
list can span many different visits, so the width term is paid only once.
-/

namespace Langton.F63.Traffic
open Finset

variable {c : State} {x y : ℤ} {W n a b T G : ℕ}

theorem Cut.outside (out : ∀ t, a ≤ t → t < b → ¬ InRect x y W (run c t).pos) :
    Cut c x y W n a b 0 0 := by
  refine ⟨∅,∅,∅,⟨by simp,by simp,by simp,by simp,?_,by simp⟩,by simp⟩
  exact fun t l r i => (out t l r i).elim

private def heads (P : Finset ℕ) (b : ℕ) :=
  (range b).filter (fun t => t ∈ P ∧ (t = 0 ∨ t-1 ∉ P))

private theorem heads_mono (P : Finset ℕ) (h : a ≤ b) : heads P a ⊆ heads P b :=
  filter_subset_filter _ (range_mono h)

private theorem last_start (P : Finset ℕ) (i : b ∈ P) :
    ∃ a, a ≤ b ∧ (∀ t, a ≤ t → t < b+1 → t ∈ P) ∧
      (heads P a).card + 1 ≤ (heads P (b+1)).card := by
  classical
  let A := (range (b+1)).filter fun a => ∀ t, a ≤ t → t < b+1 → t ∈ P
  have ne : A.Nonempty := ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),
    fun t l r => by rw [show t = b by omega];exact i⟩⟩
  let a := A.min' ne
  obtain ⟨m,f⟩ := mem_filter.mp (min'_mem A ne)
  have ab : a ≤ b := Nat.le_of_lt_succ (mem_range.mp m)
  have start : a = 0 ∨ a-1 ∉ P := by
    by_contra! bad
    have earlier : a-1 ∈ A := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      intro t l r
      rcases lt_or_ge t a with lt|ge
      · rw [show t = a-1 by omega]
        exact bad.2
      · exact f t ge r
    have : a ≤ a-1 := min'_le A _ earlier
    omega
  refine ⟨a,ab,f,card_lt_card ⟨heads_mono _ (by omega),?_⟩⟩
  intro sub
  have got := sub (show a ∈ heads P (b+1) from
    mem_filter.mpr ⟨mem_range.mpr (by omega),f _ le_rfl (by omega),start⟩)
  exact lt_irrefl a (mem_range.mp (mem_filter.mp got).1)

theorem all_visits (hn : 2 ≤ n) (v : VisitCut c x y W n) (T : ℕ) :
    let q := runCount (visits c T x y W) T
    Cut c x y W n 0 T (10*q) ((12*n-6)*q) := by
  classical
  let P := visits c T x y W
  suffices ∀ b ≤ T, Cut c x y W n 0 b (10*(heads P b).card) ((12*n-6)*(heads P b).card)
    from this T le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro le
    cases b with
    | zero => exact (Cut.empty _ _ _ _ _ _).mono (Nat.zero_le _) (Nat.zero_le _)
    | succ b =>
      by_cases inside : b ∈ P
      · obtain ⟨a,ab,whole,h⟩ := last_start P inside
        have piece := v a (b+1) (by omega) (fun t l r => (mem_filter.mp (whole t l r)).2)
        have join := Cut.add (Nat.zero_le a) (by omega) (by omega)
          (ih a (by omega) (by omega)) piece
        apply join.mono
        · omega
        · simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (12*n-6) h
      · have gap : Cut c x y W n b (b+1) 0 0 := by
          apply Cut.outside
          intro t l r hit
          obtain rfl : b = t := by omega
          exact inside (mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩)
        have sub := card_le_card (heads_mono P (show b ≤ b+1 by omega))
        apply (Cut.add (Nat.zero_le b) (by omega) (by omega)
          (ih b (by omega) (by omega)) gap).mono
        · exact Nat.mul_le_mul_left _ sub
        · exact Nat.mul_le_mul_left _ sub

theorem count_whole (d : Lists G n) : (whole d).card ≤ 2*n*(∑ a ∈ range G, d.g a) := by
  unfold whole
  rw [Finset.mul_sum]
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro a _
  unfold windows
  refine card_biUnion_le.trans ?_
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left,Finset.sum_const,smul_eq_mul]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (card_image_le.trans_eq (card_range _))

theorem Pieces.count {S E U : Finset ℕ} (p : Pieces c x y W n 0 T S E U)
    (d : Traversals G n c T y)
    (listed : ∀ s ∈ S, ∃ a < G, ∃ t < d.g a, d.start a t = s) :
    (visits c T x y W).card ≤ 2*n*(∑ a ∈ range G, d.lists.g a) + U.card := by
  classical
  have sub : visits c T x y W ⊆ whole d.lists ∪ U := by
    intro i j
    obtain ⟨r,h⟩ := mem_filter.mp j
    rcases p.cover i (Nat.zero_le _) (mem_range.mp r) h with ⟨s,m,l,u⟩|k
    · obtain ⟨a,ha,t,ht,e⟩ := listed s m
      exact mem_union_left _ (mem_biUnion.mpr ⟨a,mem_range.mpr ha,
        mem_biUnion.mpr ⟨s,mem_image.mpr ⟨t,mem_range.mpr ht,e⟩,mem_Ico.mpr ⟨l,u⟩⟩⟩)
    · exact mem_union_right _ k
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (count_whole _) _))

end Langton.F63.Traffic
