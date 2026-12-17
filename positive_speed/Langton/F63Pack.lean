import Langton.F63Graph

/-!
# Disjoint crossing paths and the cost of their deletion

If there is no path of k edges, the maximum length of a path ending at
a vertex is a rank strictly below k. Otherwise remove the vertices on
one such path and recurse. Each removed vertex can cost at most two
observed endpoints, irrespective of the two boundary conventions.
-/

namespace Langton.F63
open Finset

variable {S U : Finset V} {R k : ℕ}

private theorem extend_one {n : ℕ} {f : ℕ → V} {J : V} (h : Path S R n f)
    (hj : J ∈ S) (edge : Arrow R (f n) J) :
    ∃ g, Path S R (n+1) g ∧ g (n+1) = J := by
  refine ⟨fun i => if i ≤ n then f i else J, ⟨?_,?_⟩,by simp⟩
  · intro i _
    dsimp only
    split
    · exact h.1 _ ‹_›
    · exact hj
  · intro i hi
    by_cases lt : i < n
    · simpa [lt.le,show i+1 ≤ n by omega] using h.2 i lt
    · obtain rfl : i = n := by omega
      simpa using edge

/-- Longest incoming path lengths rank a set avoiding a k-edge path.
No order compatibility beyond the definition of a path is required. -/
theorem ranked_of_no_path (hk : 0 < k) (no : ¬ ∃ f, Path S R k f) :
    ∃ ρ, Ranked S R k ρ := by
  classical
  let D (I : V) := (range k).filter (fun n => ∃ f, Path S R n f ∧ f n = I)
  let ρ (I : V) := if h : (D I).Nonempty then (D I).max' h else 0
  have live (I : V) (hi : I ∈ S) : (D I).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr hk,fun _ => I,⟨fun _ _ => hi,?_⟩,rfl⟩⟩
    intro i z
    omega
  have spec (I : V) (hi : I ∈ S) :
      ρ I < k ∧ ∃ f, Path S R (ρ I) f ∧ f (ρ I) = I := by
    have hm : ρ I ∈ D I := by
      unfold ρ
      rw [dif_pos (live I hi)]
      exact max'_mem _ _
    exact ⟨mem_range.mp (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  refine ⟨ρ,fun I hi => (spec I hi).1,?_⟩
  intro I hi J hj h
  obtain ⟨lt,f,hf,eq⟩ := spec I hi
  obtain ⟨g,hg,hend⟩ := extend_one hf hj (by rw [eq];exact h)
  have short : ρ I + 1 < k := by
    by_contra! bad
    obtain e : ρ I + 1 = k := by omega
    exact no ⟨g,e ▸ hg⟩
  have hm : ρ I + 1 ∈ D J := mem_filter.mpr ⟨mem_range.mpr short,g,hg,hend⟩
  change ρ I + 1 ≤ ρ J
  conv => rhs; unfold ρ; rw [dif_pos (live J hj)]
  exact le_max' _ _ hm

private theorem path_inside (h : PathSet S R k U) : U ⊆ S := by
  obtain ⟨f,hf,rfl⟩ := h
  intro I hi
  obtain ⟨i,hri,rfl⟩ := mem_image.mp hi
  exact hf.1 i (Nat.le_of_lt_succ (mem_range.mp hri))

private theorem enlarge_path {S' : Finset V} (h : PathSet S R k U) (sub : S ⊆ S') :
    PathSet S' R k U := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,⟨fun i hi => sub (hf.1 i hi),hf.2⟩,e⟩

/-- Only the two endpoint dates of each discarded version can become
new holes. The estimate also covers dates outside the observation. -/
theorem holes_sdiff (S U : Finset V) (T : ℕ) :
    (holes (S \ U) T).card ≤ (holes S T).card + 2*U.card := by
  classical
  let W := U.image fun I => I.w-1
  let B := U.image fun I => I.r-1
  have cover : holes (S \ U) T ⊆ holes S T ∪ (W ∪ B) := by
    intro t ht
    obtain ⟨lt,skip⟩ := mem_filter.mp ht
    by_cases h : Has S t
    · obtain ⟨I,hi,hit⟩ := h
      have take : I ∈ U := by
        by_contra h'
        exact skip ⟨I,mem_sdiff.mpr ⟨hi,h'⟩,hit⟩
      apply mem_union_right
      rcases hit with e | e
      · exact mem_union_left _ (mem_image.mpr ⟨I,take,by omega⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨I,take,by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨lt,h⟩)
  have sizes : (W ∪ B).card ≤ 2*U.card := by
    have hw : W.card ≤ U.card := card_image_le
    have hb : B.card ≤ U.card := card_image_le
    have := card_union_le W B
    omega
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left sizes _))

/-- A greedy packing leaves a ranked complement and charges at most
two dates for each of the at most k+1 vertices in each path. -/
theorem pack_rank (S : Finset V) (R k T : ℕ) (hk : 0 < k) :
    ∃ (P : Finset (Finset V)) (A : Finset V) (ρ : V → ℕ),
      Packing S R k P ∧ A ⊆ S ∧ Ranked A R k ρ ∧
      (holes A T).card ≤ (holes S T).card + 2*(k+1)*P.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases found : ∃ f, Path S R k f
    · obtain ⟨f,hf⟩ := found
      let U := (range (k+1)).image f
      have picked : PathSet S R k U := ⟨f,hf,rfl⟩
      have here : f 0 ∈ U := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
      have smaller : S \ U ⊂ S := by
        refine ⟨sdiff_subset,fun sub => ?_⟩
        exact (mem_sdiff.mp (sub (hf.1 _ (Nat.zero_le _)))).2 here
      obtain ⟨P,A,ρ,hP,sub,ranks,cost⟩ := ih _ smaller
      have away (W : Finset V) (hw : W ∈ P) : Disjoint U W :=
        disjoint_left.mpr (fun _ hu h => (mem_sdiff.mp (path_inside (hP.1 W hw) h)).2 hu)
      have fresh : U ∉ P :=
        fun h => disjoint_left.mp (away U h) here here
      refine ⟨insert U P,A,ρ,⟨?_,?_⟩,sub.trans sdiff_subset,ranks,?_⟩
      · intro W hw
        rcases mem_insert.mp hw with rfl | h
        · exact picked
        · exact enlarge_path (hP.1 W h) sdiff_subset
      · intro X hx Y hy ne
        rcases mem_insert.mp hx with rfl | h
        · rcases mem_insert.mp hy with rfl | g
          · exact (ne rfl).elim
          · exact away Y g
        · rcases mem_insert.mp hy with rfl | g
          · exact (away X h).symm
          · exact hP.2 X h Y g ne
      · have bound := path_size picked
        have := holes_sdiff S U T
        rw [card_insert_of_not_mem fresh, Nat.mul_succ (2*(k+1)) P.card]
        omega
    · obtain ⟨ρ,hρ⟩ := ranked_of_no_path hk found
      refine ⟨∅,S,ρ,?_,Subset.rfl,hρ,by simp⟩
      simp [Packing]

end Langton.F63
