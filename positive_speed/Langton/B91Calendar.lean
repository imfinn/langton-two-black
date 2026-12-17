import Langton.B91Marks
import Langton.B91Position
import Langton.B91Transient

namespace Langton.F63.B91
open MeasureTheory Filter
noncomputable section

namespace Calendar

theorem future (x : Film) (w : Word) (i : ℕ) :
    (shift tick)^[i] (rebase w x) = rebase (w*tick^i) x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,← mul_assoc,rebase_mul _ tick x]
    rfl

theorem past (x : Film) (w : Word) (i : ℕ) :
    (shift tick).symm^[i] (rebase w x) = rebase (w*(tick^i)⁻¹) x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ',mul_inv_rev,← mul_assoc,rebase_mul _ tick⁻¹ x]
    rfl

theorem far (x : Film) (w u v : Word) :
    Far (rebase w x) u v ↔ Far x (w*u) (w*v) := by
  simp [Far,rebase,mul_assoc]

theorem same (x : Film) (w u v : Word) :
    Same (rebase w x) u v ↔ Same x (w*u) (w*v) := by
  simp only [Same,far]

theorem external_mark (x : Film) (w : Word) (b : Bool) :
    External (rebase w x) 1 b ↔ External x w b := by
  simp [External,far]

theorem span (x : Film) (w u v : Word) (m : ℕ) :
    Span (rebase w x) u v m ↔ Span x (w*u) (w*v) m := by
  simp only [Span,far,same]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun i => w*f i,h⟩
  · rintro ⟨f,h⟩
    refine ⟨fun i => w⁻¹*f i,?_⟩
    simpa only [mul_inv_cancel_left] using h

theorem marked (x : Film) (w : Word) (b : Bool) (j m : ℕ) :
    SpanMark (rebase w x) 1 b j m ↔ SpanMark x w b j m := by
  have rank : rebase w x (1,.rank j) = x (w,.rank j) := by simp [rebase]
  simp only [SpanMark,external_mark,rank,span,mul_one,one_mul]

theorem bit_meas (w : Word) (t : Test) : MeasurableSet {x : Film | x (w,t) = true} := by
  have h : Measurable fun x : Film => x (w,t) := measurable_pi_apply _
  exact h (measurableSet_singleton true)

theorem far_meas (u v : Word) : MeasurableSet {x : Film | Far x u v} := by
  unfold Far
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun m =>
    bit_meas u (.gap (u⁻¹*v) m)

theorem external_meas (w : Word) (b : Bool) :
    MeasurableSet {x : Film | External x w b} := by
  cases b <;> exact far_meas _ _

theorem span_meas (u v : Word) (m : ℕ) :
    MeasurableSet {x : Film | Span x u v m} := by
  unfold Span
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro f
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  refine (far_meas _ _).inter ((far_meas _ _).inter ?_)
  change MeasurableSet {x : Film | ∀ j, i ≠ j → ¬ Same x (f i) (f j)}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases ne : i = j
  · simp [ne]
  · simp [ne]
    rw [← measurableSet_setOf]
    exact ((far_meas (f i) (f j)).compl.inter (far_meas (f j) (f i)).compl).compl

theorem marked_meas (w : Word) (b : Bool) (j m : ℕ) :
    MeasurableSet {x : Film | SpanMark x w b j m} := by
  have rank : MeasurableSet {x : Film | x (w,.rank j) = true} :=
    bit_meas w (.rank j)
  cases b
  · exact (external_meas w false).inter
      (rank.inter ((span_meas w (w*star) m).inter (span_meas w (w*star) (m+1)).compl))
  · exact (external_meas w true).inter
      (rank.inter ((span_meas (w*star) w m).inter (span_meas (w*star) w (m+1)).compl))

end Calendar
open Calendar

variable {μ : Measure Film} [IsFiniteMeasure μ]

/-- All words, both directions, both signs, and every finite span and rank. -/
theorem ae_recurs (pres : ∀ w, MeasurePreserving (shift w) μ μ) :
    ∀ᵐ x ∂μ, Recurs x := by
  unfold Recurs
  apply ae_all_iff.mpr
  intro w
  apply ae_all_iff.mpr
  intro b
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro m
  have mh := (marked_meas 1 b j m).nullMeasurableSet (μ:=μ)
  have fw := (pres tick).conservative.ae_mem_imp_frequently_image_mem mh
  have bw := (MeasurePreserving.symm _ (pres tick)).conservative.ae_mem_imp_frequently_image_mem mh
  filter_upwards [(pres w).quasiMeasurePreserving.ae (fw.and bw)] with x h
  intro hi N
  have start := (marked x w b j m).mpr hi
  obtain ⟨i,li,yes⟩ := frequently_atTop.mp (h.1 start) N
  obtain ⟨r,lr,ok⟩ := frequently_atTop.mp (h.2 start) N
  refine ⟨⟨i,li,(marked x _ b j m).mp ?_⟩,⟨r,lr,(marked x _ b j m).mp ?_⟩⟩
  · rw [← future]
    exact yes
  · rw [← past]
    exact ok

namespace Calendar
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- Using two bits makes the increment measurable and unit-bounded even on
films outside the support, where site answers need not be consistent. -/
def increment (col : Bool) (x : Film) : ℤ :=
  if x (1,.atSite tick (if col then (1,0) else (0,1))) then 1
  else if x (1,.atSite tick (if col then (-1,0) else (0,-1))) then -1 else 0

theorem increment_meas (col : Bool) : Measurable (increment col) :=
  Measurable.ite (bit_meas _ _) measurable_const
    (Measurable.ite (bit_meas _ _) measurable_const measurable_const)

def travel (col : Bool) (x : Film) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, increment col ((shift tick)^[i] x)

theorem travel_meas (col : Bool) (n : ℕ) : Measurable fun x => travel col x n := by
  induction n with
  | zero => simp [travel]
  | succ n ih =>
    have step (x : Film) :
        travel col x (n+1) = travel col x n + increment col ((shift tick)^[n] x) :=
      Finset.sum_range_succ _ _
    simp only [step]
    exact ih.add ((increment_meas col).comp ((shift tick).measurable.iterate n))

theorem travel_add (col : Bool) (x : Film) (i j : ℕ) :
    travel col x (i+j) = travel col x i + travel col ((shift tick)^[i] x) j := by
  unfold travel
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.add_comm i l,Function.iterate_add_apply]

theorem travel_unit (col : Bool) (x : Film) (n : ℕ) :
    |travel col x (n+1) - travel col x n| ≤ 1 := by
  unfold travel
  rw [Finset.sum_range_succ,add_sub_cancel_left]
  unfold increment
  split_ifs <;> decide

theorem increment_eq (h : Replay A x) (col : Bool) (w : Word) :
    increment col (rebase w x) = axis col (pos x (w*tick)) - axis col (pos x w) := by
  have test (p : Point) : rebase w x (1,.atSite tick p) = true ↔
      vec (Replay.hd x (w*tick)) = p := by
    obtain ⟨i,a,b⟩ := ((h.position' w tick).and (h.query w tick p)).exists
    rwa [a,h.recenter,h.step_eq,add_sub_cancel_left] at b
  rw [h.step_eq]
  simp only [increment,test]
  cases col <;> cases Replay.hd x (w*tick) <;> simp [axis,vec]

theorem travel_eq (h : Replay A x) (col : Bool) (w : Word) (n : ℕ) :
    travel col (rebase w x) n = axis col (pos x (w*tick^n)) - axis col (pos x w) := by
  induction n with
  | zero => simp [travel]
  | succ n ih =>
    unfold travel at ih ⊢
    rw [Finset.sum_range_succ,ih,future,increment_eq h,pow_succ,← mul_assoc]
    omega

theorem back_eq (h : Replay A x) (col : Bool) (w : Word) (n : ℕ) :
    back (shift tick) (travel col) (rebase w x) n =
      axis col (pos x (w*(tick^n)⁻¹)) - axis col (pos x w) := by
  rw [back,past,travel_eq h,inv_mul_cancel_right]
  omega

theorem cap_at {K : ℕ} (h : Replay A x) (cap : ColumnCap x K) (col b : Bool) :
    Cap (shift tick) (travel col) {y | External y 1 b} K x := by
  intro s hits
  apply cap col b s
  intro i hi
  obtain ⟨zero,hit⟩ := hits i hi
  have eq := travel_eq h col 1 i
  rw [rebase_one,one_mul,h.pos_one,show axis col (0 : Point) = 0 by cases col <;> rfl] at eq
  have e := future x 1 i
  rw [rebase_one,one_mul] at e
  rw [e] at hit
  exact ⟨by omega,(external_mark _ _ _).mp hit⟩

end Calendar

variable {R k D L K : ℕ} {A : ℕ → Recording R k D L}

/-- At every external call both coordinates escape in opposite time
directions. Either sign is allowed for each coordinate. The only cap
assumption concerns one-sided dates at the original root coordinate. -/
theorem ae_escapes (pres : ∀ w, MeasurePreserving (shift w) μ μ)
    (rep : ∀ᵐ x ∂μ, Nonempty (Replay A x))
    (cap : ∀ᵐ x ∂μ, ColumnCap x K) : ∀ᵐ x ∂μ, Escapes x := by
  have ends (col b : Bool) := opposite_ends (shift tick) (pres tick)
    (external_meas 1 b) (travel_meas col) (travel_add col)
    (K:=K) (by
      filter_upwards [rep,cap] with x h hc
      exact cap_at h.some hc col b) (travel_unit col)
  unfold Escapes
  apply ae_all_iff.mpr
  intro w
  apply ae_all_iff.mpr
  intro b
  have both := ae_all_iff.mpr (fun col => (pres w).quasiMeasurePreserving.ae (ends col b))
  filter_upwards [rep,both] with x h hx
  intro event col
  let p := axis col (pos x w)
  let f := travel col (rebase w x)
  let g := back (shift tick) (travel col) (rebase w x)
  have ef : (fun i : ℕ => axis col (pos x (w*tick^i))) = fun i => f i + p := by
    funext i
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + p) (travel_eq h.some col w i).symm)
  have eg : (fun i : ℕ => axis col (pos x (w*(tick^i)⁻¹))) = fun i => g i + p := by
    funext i
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + p) (back_eq h.some col w i).symm)
  rw [ef,eg]
  rcases hx col ⟨0,.inl ((external_mark x w b).mpr event)⟩ with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨tendsto_atTop_add_const_right _ p u,tendsto_atBot_add_const_right _ p v⟩
  · exact .inr ⟨tendsto_atBot_add_const_right _ p u,tendsto_atTop_add_const_right _ p v⟩

end
end Langton.F63.B91
