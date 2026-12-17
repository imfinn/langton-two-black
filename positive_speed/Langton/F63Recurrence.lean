import Mathlib

/-! # B91 §4. Recurrence of the transverse span at representative roots

This is the measure-theoretic step once the representative shift, its
invariant finite measure and the measurable height have been supplied.
There is no assumption of ergodicity or of a uniform bound on height.
-/

namespace Langton.F63
open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {height : X → ℕ}

/-- Intersect the countably many full-measure sets for the exact
level sets. Each root thus revisits its own height arbitrarily late. -/
theorem recurrent_fibers (hh : Measurable height) {f : X → X}
    (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ height (f^[i] x) = height x := by
  have all : ∀ᵐ x ∂μ, ∀ b : ℕ, height x = b →
      ∃ᶠ i in atTop, height (f^[i] x) = b := by
    apply ae_all_iff.mpr
    intro b
    exact hf.conservative.ae_mem_imp_frequently_image_mem
      (hh (measurableSet_singleton b)).nullMeasurableSet
  filter_upwards [all] with x hx
  exact frequently_atTop.mp (hx (height x) rfl)

/-- Return on both sides of the same representative, to the exact
same height. The inverse preserves measure by invertibility. -/
theorem recurrent_level (S : X ≃ᵐ X) (hh : Measurable height)
    (hf : MeasurePreserving S μ μ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ,
      (∃ i : ℕ, n ≤ i ∧ height (S^[i] x) = height x) ∧
      (∃ j : ℕ, n ≤ j ∧ height (S.symm^[j] x) = height x) := by
  filter_upwards [recurrent_fibers hh hf,
    recurrent_fibers hh (MeasurePreserving.symm S hf)] with x f b
  exact fun n => ⟨f n,b n⟩

/-- A single finite B suffices for both directions and every distance. -/
theorem recurrent_heights (S : X ≃ᵐ X) (hh : Measurable height)
    (hf : MeasurePreserving S μ μ) (hb : MeasurePreserving S.symm μ μ) :
    ∀ᵐ x ∂μ, ∃ B : ℕ, ∀ n : ℕ,
      (∃ i : ℕ, n ≤ i ∧ height (S^[i] x) ≤ B) ∧
      (∃ j : ℕ, n ≤ j ∧ height (S.symm^[j] x) ≤ B) := by
  filter_upwards [recurrent_fibers hh hf,recurrent_fibers hh hb] with x f b
  refine ⟨height x,fun n => ?_⟩
  obtain ⟨i,hi,e⟩ := f n
  obtain ⟨j,hj,d⟩ := b n
  exact ⟨⟨i,hi,e.le⟩,⟨j,hj,d.le⟩⟩

omit [IsFiniteMeasure μ] in
/-- Countable generator words suffice for preservation on a representative
set D. Each word preserves the *ambient* measure. Words need not preserve
D. On D partition by the first word realizing S, then use injectivity
of S to ensure that the image pieces stay disjoint. -/
theorem reroot_preserves (S : X ≃ᵐ X) {D : Set X} (hD : MeasurableSet D)
    (invariant : S ⁻¹' D = D)
    (F : ℕ → X ≃ᵐ X) (words : ∀ i, MeasurePreserving (F i) μ μ)
    (test : ∀ i, MeasurableSet {x ∈ D | S x = F i x})
    (reach : ∀ x ∈ D, ∃ i, S x = F i x) :
    MeasurePreserving S (μ.restrict D) (μ.restrict D) := by
  classical
  let pred (x : X) (i : ℕ) := x ∉ D ∨ (x ∈ D ∧ S x = F i x)
  have ex (x : X) : ∃ i, pred x i := by
    by_cases h : x ∈ D
    · obtain ⟨i,e⟩ := reach x h
      exact ⟨i,Or.inr ⟨h,e⟩⟩
    · exact ⟨0,Or.inl h⟩
  let word (x : X) : ℕ := Nat.find (ex x)
  have mw : Measurable word := measurable_find ex (fun i => hD.compl.union (test i))
  have same (A : Set X) (ha : MeasurableSet A) (sub : A ⊆ D) : μ (S '' A) = μ A := by
    let piece (i : ℕ) := A ∩ word ⁻¹' {i}
    have meas (i : ℕ) : MeasurableSet (piece i) := ha.inter (mw (measurableSet_singleton _))
    have dis : Pairwise (fun i j => Disjoint (piece i) (piece j)) := by
      intro i j ne
      refine Set.disjoint_left.mpr (fun x hx hy => ne ?_)
      exact (show word x = i from hx.2).symm.trans hy.2
    have cover : A = ⋃ i, piece i := by
      ext x
      simp [piece]
    have mass (i : ℕ) : μ (S '' piece i) = μ (piece i) := by
      have eq : Set.EqOn S (F i) (piece i) := by
        intro x hx
        have e : pred x (word x) := Nat.find_spec (ex x)
        rw [show word x = i from hx.2] at e
        exact (e.resolve_left (not_not.mpr (sub hx.1))).2
      rw [eq.image_eq]
      have m := (words i).measure_preimage
        (((F i).measurableSet_image.mpr (meas i)).nullMeasurableSet)
      rw [Set.preimage_image_eq _ (F i).injective] at m
      exact m.symm
    have dis' : Pairwise (fun i j => Disjoint (S '' piece i) (S '' piece j)) :=
      fun _ _ ne => Set.disjoint_image_of_injective S.injective (dis ne)
    rw [cover,Set.image_iUnion,measure_iUnion dis' (fun i => S.measurableSet_image.mpr (meas i)),
      measure_iUnion dis meas]
    exact tsum_congr mass
  refine ⟨S.measurable,Measure.ext ?_⟩
  intro A ha
  rw [Measure.map_apply S.measurable ha, Measure.restrict_apply (S.measurable ha),
    Measure.restrict_apply ha]
  have e := same (S ⁻¹' (A ∩ D)) (S.measurable (ha.inter hD)) (by
    rw [Set.preimage_inter,invariant]
    exact Set.inter_subset_right)
  rw [S.image_preimage,Set.preimage_inter,invariant] at e
  exact e.symm

/-- Bilateral height recurrence for representative roots. The only
invariance hypotheses concern the countably many ambient generator words,
together with the setwise invariance of D under the representative shift. -/
theorem recurrent_reroots (S : X ≃ᵐ X) {D : Set X} (hD : MeasurableSet D)
    (invariant : S ⁻¹' D = D)
    (F : ℕ → X ≃ᵐ X) (words : ∀ i, MeasurePreserving (F i) μ μ)
    (test : ∀ i, MeasurableSet {x ∈ D | S x = F i x})
    (reach : ∀ x ∈ D, ∃ i, S x = F i x) (hh : Measurable height) :
    ∀ᵐ x ∂μ.restrict D, ∀ n : ℕ,
      (∃ i : ℕ, n ≤ i ∧ height (S^[i] x) = height x) ∧
      (∃ j : ℕ, n ≤ j ∧ height (S.symm^[j] x) = height x) :=
  recurrent_level S hh (reroot_preserves S hD invariant F words test reach)

end Langton.F63
