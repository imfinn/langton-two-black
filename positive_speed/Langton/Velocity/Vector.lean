import Langton.Velocity.RealSpeed

open Filter Finset BigOperators
open scoped Topology

namespace Langton.Velocity
noncomputable section

def coordinate (vertical : Bool) (p : Cell) : Int := if vertical then p.y else p.x

theorem coordinate_add (v : Bool) (p d : Cell) :
    coordinate v (p.add d) = coordinate v p + coordinate v d := by
  cases v <;> rfl

def coordVelocity (v : Bool) (s : State) (n : Nat) : ℝ :=
  ((coordinate v (run s n).pos - coordinate v s.pos : Int) : ℝ) / (n : ℝ)

private theorem tail_residual_bound (v : Bool) {s T P d}
    (pP : 0 < P)
    (h : ∀ n, (run s (T+n+P)).pos = (run s (T+n)).pos.add d) :
    ∃ C : Nat, ∀ n ≥ T,
      ((P:Int)*(coordinate v (run s n).pos-coordinate v s.pos)
       -(n:Int)*coordinate v d).natAbs ≤ C := by
  let R : Nat → Int := fun n => (P:Int)*(coordinate v (run s n).pos-coordinate v s.pos)
    -(n:Int)*coordinate v d
  have hr : ∀ n, R (T+n+P) = R (T+n) := by
    intro n
    unfold R
    rw [h, coordinate_add]
    push_cast
    ring
  refine ⟨∑ r ∈ range P, (R (T+r)).natAbs,?_⟩
  intro n hn
  let q := (n-T)/P
  let r := (n-T)%P
  have hrg : r < P := Nat.mod_lt _ pP
  have he : n = T+r+q*P := by
    have h := Nat.mod_add_div (n-T) P
    rw [Nat.mul_comm P] at h
    change r+q*P=n-T at h
    omega
  have hq : ∀ q, R (T+r+q*P) = R (T+r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      rw [show T+r+k*P+P = T+(r+k*P)+P by omega]
      rw [hr]
      simpa [Nat.add_assoc] using ih
  change (R n).natAbs ≤ _
  rw [he,hq]
  exact single_le_sum (f:=fun r => (R (T+r)).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hrg)

theorem coord_velocity_of_tail (v : Bool) {s T P d}
    (pP : 0 < P)
    (h : ∀ n, (run s (T+n+P)).pos = (run s (T+n)).pos.add d) :
    Tendsto (coordVelocity v s) atTop (𝓝 (((coordinate v d : Int):ℝ)/(P:ℝ))) := by
  obtain ⟨C,hC⟩ := tail_residual_bound v pP h
  apply Metric.tendsto_atTop.mpr
  intro ε hp
  obtain ⟨N,hN⟩ := exists_nat_gt ((C:ℝ)/ε)
  refine ⟨max T (max 1 N),?_⟩
  intro n hn
  have hnT : T ≤ n := le_of_max_le_left hn
  have hn1 : 0 < n := by
    have := le_of_max_le_left (le_of_max_le_right hn)
    omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hpR : (0:ℝ) < P := by exact_mod_cast pP
  have hp1 : (1:ℝ) ≤ P := by exact_mod_cast pP
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right (le_of_max_le_right hn))
  have hcn : (C:ℝ) < (n:ℝ)*ε := (div_lt_iff₀ hp).mp (hN.trans_le hnN)
  let R : Int := (P:Int)*(coordinate v (run s n).pos-coordinate v s.pos)
       -(n:Int)*coordinate v d
  have hz : (R.natAbs:ℝ) ≤ C := by exact_mod_cast hC n hnT
  have hu : |(R:ℝ)| = (R.natAbs:ℝ) := by rw [← Int.cast_abs, ← Int.cast_natAbs]
  rw [Real.dist_eq]
  have hi : coordVelocity v s n - ((coordinate v d:Int):ℝ)/(P:ℝ) =
      (R:ℝ)/((n:ℝ)*(P:ℝ)) := by
    unfold coordVelocity R
    push_cast
    field_simp [ne_of_gt hnR,ne_of_gt hpR]
    · ring
  rw [hi,abs_div,abs_of_pos (mul_pos hnR hpR),hu]
  have hb : (C:ℝ) < ε*((n:ℝ)*(P:ℝ)) := by
    have hq := mul_le_mul_of_nonneg_left hp1 (mul_nonneg (le_of_lt hp) (le_of_lt hnR))
    nlinarith only [hcn,hq]
  exact (div_lt_iff₀ (mul_pos hnR hpR)).mpr (hz.trans_lt hb)

theorem coord_velocity_of_zero {s : State} (hf : FiniteSeed s) (h : ¬ Translating s) (v : Bool) :
    Tendsto (coordVelocity v s) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp (speed_tends_to_zero hf h)) ε hε
  refine ⟨N,?_⟩
  intro n hn
  have hs := hN n hn
  rw [Real.dist_eq,sub_zero] at hs ⊢
  have hNn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  let z : Int := coordinate v (run s n).pos-coordinate v s.pos
  have ha : |(z:ℝ)| ≤ (escape s n:ℝ) := by
    rw [← Int.cast_abs, ← Int.cast_natAbs]
    exact_mod_cast (show z.natAbs ≤ escape s n by
      cases v
      · exact le_max_left _ _
      · exact le_max_right _ _)
  have hb : |coordVelocity v s n| ≤ speed s n := by
    unfold coordVelocity speed
    rw [abs_div, abs_of_nonneg hNn]
    exact div_le_div_of_nonneg_right ha hNn
  exact hb.trans_lt ((le_abs_self _).trans_lt hs)

/-- Every ordinary finite-seed ant has a rational limiting velocity in
    both coordinates. A translator has d/P; all other seeds have 0. -/
theorem rational_velocity (s : State) (hf : FiniteSeed s) :
    ∃ vx vy : ℚ, Tendsto (coordVelocity false s) atTop (𝓝 (vx:ℝ)) ∧
      Tendsto (coordVelocity true s) atTop (𝓝 (vy:ℝ)) := by
  by_cases hh : Translating s
  · obtain ⟨T,P,d,hP,_,hh⟩ := hh
    refine ⟨(coordinate false d:Int)/(P:ℚ), (coordinate true d:Int)/(P:ℚ),?_⟩
    exact_mod_cast (show
      Tendsto (coordVelocity false s) atTop (𝓝 (((coordinate false d:Int):ℝ)/(P:ℝ))) ∧
      Tendsto (coordVelocity true s) atTop (𝓝 (((coordinate true d:Int):ℝ)/(P:ℝ))) from
      ⟨coord_velocity_of_tail false hP (fun n => (hh n).1),
       coord_velocity_of_tail true hP (fun n => (hh n).1)⟩)
  · exact ⟨0,0,by simpa using coord_velocity_of_zero hf hh false,
      by simpa using coord_velocity_of_zero hf hh true⟩

#print axioms rational_velocity

end
end Langton.Velocity
