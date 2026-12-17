import Mathlib

/-!
# B91 §2. A limit law for uniform roots in finite observations

A countable product of bits can record every finite comparison in a
rooted graph. Each finite observation has a uniform distribution on its
dates, with all rerootings realized by permutations. Extract one subsequence
simultaneously on all clopens. The limit extends from the clopen algebra
by compactness, since each clopen cover of a clopen set has a finite
subcover. Rerooting invariance passes to this Borel probability measure.

The theorem applies to the data supplied by the caller. No assertion
that the finite permutations already encode defect-free graphs is needed.
-/

namespace Langton.F63.B91

open MeasureTheory Filter TopologicalSpace Finset
open scoped ENNReal Topology

variable {X : Type*} {t : ℕ}

/-- Count dates rather than distinct labels. A label may occur more than once. -/
noncomputable def freq (r : Fin t → X) (U : Set X) : ℝ≥0∞ := by
  classical
  exact ((univ.filter (fun i => r i ∈ U)).card : ℝ≥0∞) / t

@[simp] theorem freq_empty (r : Fin t → X) : freq r ∅ = 0 := by
  classical
  simp [freq]

theorem freq_univ (r : Fin t → X) (ht : 0 < t) : freq r Set.univ = 1 := by
  classical
  simpa [freq] using ENNReal.div_self (show (t : ℝ≥0∞) ≠ 0 by exact_mod_cast ht.ne')
    (ENNReal.natCast_ne_top t)

theorem freq_union (r : Fin t → X) {U V : Set X} (h : Disjoint U V) :
    freq r (U ∪ V) = freq r U + freq r V := by
  classical
  have dis : Disjoint (univ.filter (fun i => r i ∈ U)) (univ.filter (fun i => r i ∈ V)) :=
    disjoint_left.mpr (fun _ a b => Set.disjoint_left.mp h (mem_filter.mp a).2 (mem_filter.mp b).2)
  unfold freq
  rw [← ENNReal.add_div,← Nat.cast_add,← card_union_of_disjoint dis]
  apply congrArg (fun s : Finset (Fin t) => (s.card : ℝ≥0∞) / t)
  ext i
  simp

/-- A permutation of dates can preserve a frequency even when distinct
dates have identical encodings. -/
theorem freq_preimage (r : Fin t → X) (f : X → X) (P : Equiv.Perm (Fin t))
    (act : ∀ i, r (P i) = f (r i)) (U : Set X) : freq r (f ⁻¹' U) = freq r U := by
  classical
  have count : (univ.filter (fun i => r i ∈ f ⁻¹' U)).card =
      (univ.filter (fun i => r i ∈ U)).card := by
    apply card_bij (fun i _ => P i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by rw [act i]; exact (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ eq => P.injective eq
    · intro j hj
      obtain ⟨i,rfl⟩ := P.surjective j
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      rw [Set.mem_preimage,← act i]
      exact (mem_filter.mp hj).2
  unfold freq
  rw [count]

section Clopen

variable [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
private theorem ring_clopen : IsSetRing {s : Set X | IsClopen s} :=
  ⟨isClopen_empty,fun _ _ h k => IsClopen.union h k,fun _ _ h k => IsClopen.diff h k⟩

/-- The countable subadditivity required by the extension theorem follows
from a finite subcover of the union, since the union too is clopen. -/
private theorem sigma_clopen (m : AddContent {s : Set X | IsClopen s}) :
    m.IsSigmaSubadditive := by
  intro f hf hu
  have hc : IsClopen (⋃ i, f i) := hu
  obtain ⟨J,hJ⟩ := hc.isClosed.isCompact.elim_finite_subcover f
    (fun i => (show IsClopen (f i) from hf i).isOpen) (Set.Subset.refl _)
  have eq : (⋃ i, f i) = ⋃ i ∈ J, f i :=
    Set.Subset.antisymm hJ (Set.iUnion₂_subset (fun i _ => Set.subset_iUnion f i))
  rw [eq]
  exact (addContent_biUnion_le ring_clopen (fun i _ => hf i)).trans (ENNReal.sum_le_tsum J)

variable [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private theorem generated :
    ‹MeasurableSpace X› = MeasurableSpace.generateFrom {s : Set X | IsClopen s} :=
  (BorelSpace.measurable_eq (α:=X)).trans isTopologicalBasis_isClopen.borel_eq_generateFrom

/-- A single subsequence works for every clopen, independently of any
choice of generators or subsequent exceptional sets. -/
theorem clopen_limit {T : ℕ → ℕ} (pos : ∀ n, 0 < T n) (r : ∀ n, Fin (T n) → X) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono φ ∧
      ∀ U : Set X, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U)) := by
  classical
  letI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let F (n : ℕ) (U : Clopens X) := freq (r n) (U : Set X)
  obtain ⟨a,φ,hφ,conv⟩ := CompactSpace.tendsto_subseq F
  let L (U : Set X) : ℝ≥0∞ := if h : IsClopen U then a ⟨U,h⟩ else 0
  have lim (U : Set X) (hu : IsClopen U) :
      Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (L U)) := by
    rw [show L U = a ⟨U,hu⟩ from dif_pos hu]
    exact tendsto_pi_nhds.mp conv ⟨U,hu⟩
  have empty : L ∅ = 0 := by
    apply tendsto_nhds_unique (lim ∅ isClopen_empty)
    simp only [freq_empty]
    exact tendsto_const_nhds
  have one : L Set.univ = 1 := by
    apply tendsto_nhds_unique (lim Set.univ isClopen_univ)
    simpa only [freq_univ _ (pos _)] using
      (tendsto_const_nhds (x:=(1 : ℝ≥0∞)) (f:=atTop (α:=ℕ)))
  have add {U V : Set X} (hu : IsClopen U) (hv : IsClopen V) (dis : Disjoint U V) :
      L (U ∪ V) = L U + L V := by
    apply tendsto_nhds_unique (lim _ (hu.union hv))
    simp only [freq_union _ dis]
    exact (lim U hu).add (lim V hv)
  let m := IsSetRing.addContent_of_union L ring_clopen empty add
  let μ : Measure X := m.measure ring_clopen.isSetSemiring generated.le (sigma_clopen m)
  have eq (U : Set X) (h : IsClopen U) : μ U = L U :=
    m.measure_eq ring_clopen.isSetSemiring generated (sigma_clopen m) h
  refine ⟨μ,φ,⟨(eq _ isClopen_univ).trans one⟩,hφ,?_⟩
  intro U h
  rw [eq U h]
  exact lim U h

variable {T : ℕ → ℕ} {r : ∀ n, Fin (T n) → X} {μ : Measure X} {φ : ℕ → ℕ}

/-- The limiting distribution is invariant under every continuous map
realized by a permutation on the finite observations. -/
theorem preserves_limit [IsProbabilityMeasure μ]
    (lim : ∀ U : Set X, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U)))
    {f : X → X} (cont : Continuous f) (P : ∀ n, Equiv.Perm (Fin (T n)))
    (action : ∀ n i, r n (P n i) = f (r n i)) :
    MeasurePreserving f μ μ := by
  have pi : IsPiSystem {s : Set X | IsClopen s} := fun _ hu _ hv _ => IsClopen.inter hu hv
  refine ⟨cont.measurable,Eq.symm ?_⟩
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ) generated pi
    (by ext x; exact ⟨fun _ => trivial,fun _ => Set.mem_iUnion.mpr ⟨0,trivial⟩⟩)
    (fun _ => isClopen_univ) (fun _ => measure_ne_top _ _)
  intro U hu
  change IsClopen U at hu
  rw [Measure.map_apply cont.measurable hu.isOpen.measurableSet]
  have pre := lim _ (hu.preimage cont)
  simp only [freq_preimage _ _ (P _) (action _) U] at pre
  exact tendsto_nhds_unique (lim U hu) pre

omit [BorelSpace X]

/-- Simultaneously avoid all null clopens. -/
theorem ae_clopen_support (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ U : Set X, IsClopen U → x ∈ U → μ U ≠ 0 := by
  letI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  have all : ∀ᵐ x ∂μ, ∀ U : Clopens X, x ∈ (U : Set X) → μ (U : Set X) ≠ 0 := by
    apply ae_all_iff.mpr
    intro U
    by_cases e : μ (U : Set X) = 0
    · filter_upwards [measure_zero_iff_ae_nmem.mp e] with x hx
      exact fun h => (hx h).elim
    · exact Eventually.of_forall (fun _ _ => e)
  filter_upwards [all] with x hx
  exact fun U h => hx ⟨U,h⟩

/-- Every neighbourhood of almost every sample occurs in all sufficiently
late members of the extracted subsequence, at some date in each one. -/
theorem ae_eventually_represented
    (lim : ∀ U : Set X, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U))) :
    ∀ᵐ x ∂μ, ∀ U : Set X, IsOpen U → x ∈ U →
      ∀ᶠ j in atTop, ∃ i, r (φ j) i ∈ U := by
  classical
  filter_upwards [ae_clopen_support μ] with x hx
  intro U hu xu
  obtain ⟨V,hv,xv,sub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (hu.mem_nhds xu)
  have nonzero := hx V hv xv
  filter_upwards [(lim V hv).eventually (eventually_ne_nhds nonzero)] with j hj
  by_contra! bad
  have empty : (univ.filter (fun i => r (φ j) i ∈ V)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun i _ h => bad i (sub h)
  exact hj (by unfold freq; rw [empty]; simp)

theorem ae_arbitrarily_late (mono : StrictMono φ)
    (lim : ∀ U : Set X, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U))) :
    ∀ᵐ x ∂μ, ∀ U : Set X, IsOpen U → x ∈ U → ∀ N : ℕ, ∃ n ≥ N, ∃ i, r n i ∈ U := by
  filter_upwards [ae_eventually_represented lim] with x hx
  intro U hu xu N
  obtain ⟨j,high,hit⟩ := ((eventually_ge_atTop N).and (hx U hu xu)).exists
  exact ⟨φ j,high.trans (mono.id_le j),hit⟩

end Clopen

/-- Simultaneous rooting on countably many bits. The set of continuous
rerootings need not be countable. The subsequence is chosen once, before
the rerooting or the finite comparison to be tested. -/
theorem compact_law {ι γ : Type*} [Countable ι] {T : ℕ → ℕ}
    (pos : ∀ n, 0 < T n) (r : ∀ n, Fin (T n) → ι → Bool)
    (f : γ → (ι → Bool) → ι → Bool) (cont : ∀ g, Continuous (f g))
    (P : γ → ∀ n, Equiv.Perm (Fin (T n))) (action : ∀ g n i, r n (P g n i) = f g (r n i)) :
    ∃ (μ : Measure (ι → Bool)) (φ : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono φ ∧
      (∀ g, MeasurePreserving (f g) μ μ) ∧
      (∀ U, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U))) ∧
      ∀ᵐ x ∂μ, ∀ U, IsOpen U → x ∈ U → ∀ N : ℕ, ∃ n ≥ N, ∃ i, r n i ∈ U := by
  obtain ⟨μ,φ,hμ,mono,lim⟩ := clopen_limit pos r
  exact ⟨μ,φ,hμ,mono,fun g => preserves_limit lim (cont g) (P g) (action g),lim,
    ae_arbitrarily_late mono lim⟩

end Langton.F63.B91
