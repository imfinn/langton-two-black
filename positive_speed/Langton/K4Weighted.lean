import Langton.B91Law

/-! A clopen limiting law is invariant if only a negligible set of sampled
dates lacks an injective image. The unsampled dates are never concatenated. -/
namespace Langton.F63.K4
open MeasureTheory Filter Finset TopologicalSpace B91
open scoped ENNReal Topology
noncomputable section
open Classical

variable {X : Type*} {t : ℕ}

def hits (r : Fin t → X) (U : Set X) := univ.filter fun i => r i ∈ U

theorem hits_compl (r : Fin t → X) (U : Set X) :
    (hits r U).card + (hits r Uᶜ).card = t := by
  simpa [hits] using filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => r i ∈ U)

/-- A small additive error per sample, without a uniform rate of convergence. -/
private theorem comparison {r : Fin t → X} {U V : Set X} {b n : ℕ}
    (cost : n*b < t) (le : (hits r U).card ≤ (hits r V).card + b) :
    freq r U * n ≤ freq r V * n + 1 := by
  have ht : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.zero_le _ |>.trans_lt cost).ne'
  have h : (hits r U).card * n ≤ (hits r V).card * n + t :=
    (Nat.mul_le_mul_right n le).trans (by rw [Nat.add_mul, Nat.mul_comm b n]; omega)
  change ((hits r U).card : ℝ≥0∞)/t*n ≤ ((hits r V).card : ℝ≥0∞)/t*n+1
  rw [← ENNReal.mul_div_right_comm,← ENNReal.mul_div_right_comm,
    ← ENNReal.div_self ht (ENNReal.natCast_ne_top t), ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

theorem squeeze_nat {a b : ℝ≥0∞} {K : ℕ}
    (h : ∀ n : ℕ, a*n ≤ b*n + (K : ℝ≥0∞)) : a ≤ b := by
  by_contra! bad
  have m : (a-b)*⊤ ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.iSup_natCast, ENNReal.mul_iSup]
    apply iSup_le
    intro n
    rw [ENNReal.sub_mul (fun _ _ => ENNReal.natCast_ne_top n),tsub_le_iff_right,add_comm]
    exact h n
  rw [ENNReal.mul_top (tsub_pos_of_lt bad).ne'] at m
  exact (ENNReal.natCast_ne_top K) (top_unique m)

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {T : ℕ → ℕ} {r : ∀ n, Fin (T n) → X} {μ : Measure X} {φ : ℕ → ℕ}

omit [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
theorem limit_compare (mono : StrictMono φ)
    (lim : ∀ U : Set X, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U)))
    {U V : Set X} (u : IsClopen U) (v : IsClopen V)
    (est : ∀ n, ∃ b, n*b < T n ∧ (hits (r n) U).card ≤ (hits (r n) V).card+b) :
    μ U ≤ μ V := by
  apply squeeze_nat (K:=1)
  intro n
  simp only [Nat.cast_one]
  apply le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.mul_const (lim U u) (Or.inr (ENNReal.natCast_ne_top n)))
    ((ENNReal.Tendsto.mul_const (lim V v) (Or.inr (ENNReal.natCast_ne_top n))).add tendsto_const_nhds)
  filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop n)] with i bound
  obtain ⟨b,e,h⟩ := est (φ i)
  exact comparison ((Nat.mul_le_mul_right b bound).trans_lt e) h

theorem almost_invariant [IsProbabilityMeasure μ] (mono : StrictMono φ)
    (lim : ∀ U : Set X, IsClopen U → Tendsto (fun j => freq (r (φ j)) U) atTop (𝓝 (μ U)))
    {f : X → X} (cont : Continuous f)
    (est : ∀ n U, ∃ b, n*b < T n ∧
      (hits (r n) (f ⁻¹' U)).card ≤ (hits (r n) U).card+b) : MeasurePreserving f μ μ := by
  have gen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {s : Set X | IsClopen s} :=
    (BorelSpace.measurable_eq (α:=X)).trans isTopologicalBasis_isClopen.borel_eq_generateFrom
  have pi : IsPiSystem {s : Set X | IsClopen s} := fun _ hu _ hv _ => IsClopen.inter hu hv
  refine ⟨cont.measurable,?_⟩
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ) gen pi
    (by ext x; exact ⟨fun _ => trivial,fun _ => Set.mem_iUnion.mpr ⟨0,trivial⟩⟩)
    (fun _ => isClopen_univ) (fun _ => measure_ne_top _ _)
  intro U hu
  change IsClopen U at hu
  rw [Measure.map_apply cont.measurable hu.isOpen.measurableSet]
  refine le_antisymm (limit_compare mono lim (hu.preimage cont) hu (fun n => est n U))
    (limit_compare mono lim hu (hu.preimage cont) ?_)
  intro n
  obtain ⟨b,a,h⟩ := est n Uᶜ
  rw [Set.preimage_compl] at h
  have := hits_compl (r n) U
  have := hits_compl (r n) (f ⁻¹' U)
  exact ⟨b,a,by omega⟩

end
end Langton.F63.K4
