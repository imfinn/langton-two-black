import Mathlib

/-! # B91. Column transience from a stationary cap on marked visits

Compare each marked root and its i-th future call after shifting both so
that the future call has date N-1. Stationarity preserves each summand.
The shifted marked roots all sit in the same column when the displacement
is prescribed. Counting them costs at most K. Summability and the first
Borel–Cantelli lemma then give transience at every marked root almost surely.
-/

namespace Langton.F63.B91
open MeasureTheory Filter Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {S : X → X} {f : X → ℕ → ℤ} {E : Set X} {K : ℕ}

/-- Stating the visit cap on arbitrary finite samples also excludes
an infinite set of visits. -/
def Cap (S : X → X) (f : X → ℕ → ℤ) (E : Set X) (K : ℕ) (x : X) :=
  ∀ A : Finset ℕ, (∀ i ∈ A, f x i = 0 ∧ S^[i] x ∈ E) → A.card ≤ K

omit [IsFiniteMeasure μ] in
private theorem levels (hs : MeasurePreserving S μ μ)
    (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (cap : ∀ᵐ x ∂μ, Cap S f E K x) :
    ∀ᵐ x ∂μ, ∀ q : ℤ, ∀ A : Finset ℕ, (∀ i ∈ A, f x i = q ∧ S^[i] x ∈ E) → A.card ≤ K := by
  have all : ∀ᵐ x ∂μ, ∀ i : ℕ, Cap S f E K (S^[i] x) :=
    ae_all_iff.mpr fun i => (hs.iterate i).quasiMeasurePreserving.ae cap
  filter_upwards [all] with x h
  intro q A mark
  rcases A.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  let j := A.min' ne
  have hj := (mark j (A.min'_mem ne)).1
  let g (i : ℕ) := i-j
  have eq : (A.image g).card = A.card := by
    refine card_image_iff.mpr ?_
    intro i hi l hl same
    have : j ≤ i := min'_le A i hi
    have : j ≤ l := min'_le A l hl
    unfold g at same
    omega
  rw [← eq]
  apply h j
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  obtain ⟨a,b⟩ := mark l hl
  have lt : j ≤ l := min'_le A l hl
  have e := add x j (l-j)
  rw [Nat.add_sub_of_le lt] at e
  unfold g
  exact ⟨by omega,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt]; exact b⟩

/-- Bounded multiplicity of shifted tests gives summable measures. -/
private theorem finite_tests {A : ℕ → Set X}
    (hs : MeasurePreserving S μ μ) (meas : ∀ i, MeasurableSet (A i)) (shift : ℕ → ℕ → ℕ)
    (bound : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ B : Finset ℕ, B ⊆ range N →
      (∀ i ∈ B, S^[shift N i] x ∈ A i) → B.card ≤ K) :
    ∀ᵐ x ∂μ, {i | x ∈ A i}.Finite := by
  classical
  apply ae_finite_setOf_mem
  apply ne_top_of_le_ne_top (show (K : ℝ≥0∞) * μ Set.univ ≠ ⊤ by finiteness)
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  let B (i : ℕ) := S^[shift N i] ⁻¹' A i
  have mb (i) : MeasurableSet (B i) := (hs.iterate _).measurable (meas i)
  calc
    _ = ∑ i ∈ range N, ∫⁻ x, (B i).indicator 1 x ∂μ := by
      apply sum_congr rfl
      intro i _
      rw [lintegral_indicator_one (mb i)]
      exact ((hs.iterate _).measure_preimage (meas i).nullMeasurableSet).symm
    _ = ∫⁻ x, ∑ i ∈ range N, (B i).indicator 1 x ∂μ :=
      (lintegral_finset_sum _ (fun i _ => measurable_one.indicator (mb i))).symm
    _ ≤ ∫⁻ _ : X, (K : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [bound] with x h
      have le := h N ((range N).filter (fun i => x ∈ B i)) (filter_subset _ _)
        (fun i hi => (mem_filter.mp hi).2)
      simp only [Set.indicator_apply,Pi.one_apply,sum_boole]
      exact_mod_cast le
    _ = _ := lintegral_const _

/-- A.e. marked root has finitely many forward visits to every column,
including its own. No invertibility or step-size bound is required. -/
theorem finite_at_event (hs : MeasurePreserving S μ μ) (he : MeasurableSet E)
    (hf : ∀ i, Measurable fun x => f x i)
    (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (cap : ∀ᵐ x ∂μ, Cap S f E K x) :
    ∀ᵐ x ∂μ, x ∈ E → ∀ q : ℤ, {i | f x i = q}.Finite := by
  have each (q : ℤ) : ∀ᵐ x ∂μ, {i | x ∈ E ∧ f x i = q}.Finite := by
    apply finite_tests (K:=K) (A:=fun i => E ∩ {x | f x i = q}) hs
      (fun i => he.inter ((hf i) (measurableSet_singleton q))) (fun N i => N-1-i)
    filter_upwards [levels hs add cap] with x h
    intro N B sub hit
    let g (i : ℕ) := N-1-i
    have eq : (B.image g).card = B.card := by
      refine card_image_iff.mpr ?_
      intro i hi j hj same
      have := mem_range.mp (sub hi)
      have := mem_range.mp (sub hj)
      unfold g at same
      omega
    rw [← eq]
    apply h (f x (N-1)-q)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp (sub hj)
    have E₁ : S^[g j] x ∈ E := (hit j hj).1
    have E₂ : f (S^[g j] x) j = q := (hit j hj).2
    have e := add x (g j) j
    rw [show g j+j = N-1 by unfold g; omega] at e
    exact ⟨by omega,E₁⟩
  filter_upwards [ae_all_iff.mpr each] with x h
  intro hx q
  simpa only [hx,true_and] using h q

/-- Displacement to the past from the present origin. -/
def back (S : X ≃ᵐ X) (f : X → ℕ → ℤ) (x : X) (n : ℕ) := -f (S.symm^[n] x) n

private theorem cancel (S : X ≃ᵐ X) (x : X) (n : ℕ) :
    S^[n] (S.symm^[n] x) = x :=
  Function.LeftInverse.iterate (show Function.LeftInverse S S.symm from S.apply_symm_apply) n x

theorem back_add (S : X ≃ᵐ X) (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (x : X) (i j : ℕ) : back S f x (i+j) = back S f x i + back S f (S.symm^[i] x) j := by
  unfold back
  rw [Nat.add_comm i j,Function.iterate_add_apply,add _ j i,cancel]
  omega

/-- Shifting a backward test i steps forward places its marked root
at date i, hence the same forward cap also handles backward visits. -/
theorem finite_back_at_event (S : X ≃ᵐ X) (hs : MeasurePreserving S μ μ) (he : MeasurableSet E)
    (hf : ∀ i, Measurable fun x => f x i)
    (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (cap : ∀ᵐ x ∂μ, Cap S f E K x) :
    ∀ᵐ x ∂μ, x ∈ E → ∀ q : ℤ, {i | back S f x i = q}.Finite := by
  have each (q : ℤ) : ∀ᵐ x ∂μ, {i | x ∈ E ∧ back S f x i = q}.Finite := by
    have m (i : ℕ) : Measurable fun x => back S f x i :=
      ((hf i).comp (S.symm.measurable.iterate i)).neg
    apply finite_tests (K:=K) (A:=fun i => E ∩ {x | back S f x i = q}) hs
      (fun i => he.inter ((m i) (measurableSet_singleton q))) (fun _ i => i)
    filter_upwards [levels hs add cap] with x h
    intro N B _ hit
    apply h (-q)
    intro i hi
    have eq : -f (S.symm^[i] (S^[i] x)) i = q := (hit i hi).2
    rw [show S.symm^[i] (S^[i] x) = x from cancel S.symm x i] at eq
    exact ⟨by omega,(hit i hi).1⟩
  filter_upwards [ae_all_iff.mpr each] with x h
  intro hx q
  simpa only [hx,true_and] using h q

private def Leaves (g : ℕ → ℤ) := ∀ q : ℤ, ∀ᶠ n in atTop, g n ≠ q

private theorem leaves_finite {g : ℕ → ℤ} (h : ∀ q : ℤ, {i | g i = q}.Finite) : Leaves g := by
  intro q
  rw [← Nat.cofinite_eq_atTop]
  exact (h q).eventually_cofinite_nmem

omit [MeasurableSpace X] in
private theorem leaves_shift (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (x : X) (i : ℕ) : Leaves (f (S^[i] x)) ↔ Leaves (f x) := by
  constructor
  · intro h q
    obtain ⟨N,e⟩ := eventually_atTop.mp (h (q-f x i))
    apply eventually_atTop.mpr
    refine ⟨i+N,?_⟩
    intro n hn
    have ne := e (n-i) (by omega)
    have eq := add x i (n-i)
    rw [Nat.add_sub_of_le (by omega : i ≤ n)] at eq
    omega
  · intro h q
    obtain ⟨N,e⟩ := eventually_atTop.mp (h (f x i + q))
    apply eventually_atTop.mpr
    refine ⟨N,?_⟩
    intro n hn same
    exact e (i+n) (by omega) (by rw [add,same])

omit [IsFiniteMeasure μ] in
private theorem leaves_role (S : X ≃ᵐ X) (hs : MeasurePreserving S μ μ)
    (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (finite : ∀ᵐ x ∂μ, x ∈ E → ∀ q : ℤ, {i | f x i = q}.Finite) :
    ∀ᵐ x ∂μ, (∃ i : ℕ, S^[i] x ∈ E ∨ S.symm^[i] x ∈ E) → Leaves (f x) := by
  have all (g : X → X) (hg : MeasurePreserving g μ μ) :
      ∀ᵐ x ∂μ, ∀ i : ℕ, g^[i] x ∈ E → Leaves (f (g^[i] x)) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(hg.iterate i).quasiMeasurePreserving.ae finite] with x hx
    exact fun hit => leaves_finite (hx hit)
  filter_upwards [all S hs,all S.symm (MeasurePreserving.symm S hs)] with x a b
  rintro ⟨i,hi|hi⟩
  · exact (leaves_shift add x i).mp (a i hi)
  · have h := (leaves_shift add _ i).mpr (b i hi)
    rwa [cancel] at h

/-- An integer walk with steps of at most one cannot switch sides after
its last visit to a given level. -/
private theorem ends {g : ℕ → ℤ} (h : Leaves g) (unit : ∀ i, |g (i+1)-g i| ≤ 1) :
    Tendsto g atTop atTop ∨ Tendsto g atTop atBot := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (h 0)
  have sign (n : ℕ) (le : N ≤ n) : (0 < g N ↔ 0 < g n) := by
    induction n,le using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      have := hn n le
      have := hn (n+1) (by omega)
      have := abs_le.mp (unit n)
      omega
  have avoid (l r : ℤ) : ∀ᶠ n in atTop, ∀ z ∈ Icc l r, g n ≠ z :=
    (eventually_all_finset _).mpr fun z _ => h z
  by_cases pos : 0 < g N
  · left
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop N,avoid 0 b] with n ge miss
    have := (sign n ge).mp pos
    exact le_of_not_ge fun le => miss (g n) (mem_Icc.mpr ⟨by omega,le⟩) rfl
  · right
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop N,avoid b 0] with n ge miss
    have := sign n ge
    exact le_of_not_ge fun le => miss (g n) (mem_Icc.mpr ⟨le,by omega⟩) rfl

/-- If all sufficiently late displacements are on one side of zero,
the backward walk almost surely cannot eventually stay on that same side.
Recur to the same displacement condition with the same waiting threshold. -/
private theorem recur_sign (S : X ≃ᵐ X) (hs : MeasurePreserving S μ μ)
    (hf : ∀ i, Measurable fun x => f x i)
    (P : ℤ → Prop) (excl : ∀ z, P z → P (-z) → False) :
    ∀ᵐ x ∂μ, (∀ᶠ i in atTop, P (f x i)) → (∀ᶠ i in atTop, P (back S f x i)) → False := by
  let A (n : ℕ) := {x | ∀ i, n ≤ i → P (f x i)}
  have meas (n : ℕ) : MeasurableSet (A n) := by
    unfold A
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases h : n ≤ i
    · simp only [h,true_implies]
      exact (hf i) (Set.to_countable {z | P z}).measurableSet
    · simp [h]
  have recur : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ A n → ∃ᶠ i in atTop, S.symm^[i] x ∈ A n :=
    ae_all_iff.mpr fun n =>
      (MeasurePreserving.symm S hs).conservative.ae_mem_imp_frequently_image_mem
        (meas n).nullMeasurableSet
  filter_upwards [recur] with x h
  intro left right
  obtain ⟨n,l⟩ := eventually_atTop.mp left
  obtain ⟨m,r⟩ := eventually_atTop.mp right
  obtain ⟨i,le,hit⟩ := frequently_atTop.mp (h n l) (max n m)
  exact excl _ (hit i (by omega)) (r i (by omega))

/-- A marked role escapes in both time directions, with opposite ends.
Stationarity is required of the root distribution. No ergodicity,
speed gap or lower bound on the frequency of marks is assumed. -/
theorem opposite_ends (S : X ≃ᵐ X) (hs : MeasurePreserving S μ μ) (he : MeasurableSet E)
    (hf : ∀ i, Measurable fun x => f x i)
    (add : ∀ x i j, f x (i+j) = f x i + f (S^[i] x) j)
    (cap : ∀ᵐ x ∂μ, Cap S f E K x) (unit : ∀ x n, |f x (n+1)-f x n| ≤ 1) :
    ∀ᵐ x ∂μ, (∃ i : ℕ, S^[i] x ∈ E ∨ S.symm^[i] x ∈ E) →
      (Tendsto (f x) atTop atTop ∧ Tendsto (back S f x) atTop atBot) ∨
      (Tendsto (f x) atTop atBot ∧ Tendsto (back S f x) atTop atTop) := by
  have bunit (x : X) (n : ℕ) : |back S f x (n+1)-back S f x n| ≤ 1 := by
    have one (y : X) : |f y 1| ≤ 1 := by
      have zero := add y 0 0
      simp only [zero_add,Function.iterate_zero_apply] at zero
      have z : f y 0 = 0 := by omega
      simpa [z] using unit y 0
    rw [back_add S add,add_sub_cancel_left,back,abs_neg]
    exact one _
  have fw := leaves_role S hs add (finite_at_event hs he hf add cap)
  have bw := leaves_role S.symm (MeasurePreserving.symm S hs) (back_add S add)
    (finite_back_at_event S hs he hf add cap)
  filter_upwards [fw,bw,recur_sign S hs hf (fun z => 0 < z) (by intros; omega),
    recur_sign S hs hf (fun z => z < 0) (by intros; omega)] with x fwd bwd up down
  rintro ⟨i,h⟩
  rcases ends (fwd ⟨i,h⟩) (unit x) with p|p <;>
    rcases ends (bwd ⟨i,h.symm⟩) (bunit x) with q|q
  · exact (up (p.eventually (eventually_gt_atTop 0))
      (q.eventually (eventually_gt_atTop 0))).elim
  · exact .inl ⟨p,q⟩
  · exact .inr ⟨p,q⟩
  · exact (down (p.eventually (eventually_lt_atBot 0))
      (q.eventually (eventually_lt_atBot 0))).elim

end Langton.F63.B91
