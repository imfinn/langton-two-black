import ShortestHighway.SpeedOracle

namespace Highway.Crossing

/-- Uniform upper bound on the depth reached with at most k entries. -/
def BoundedDepth (k : Nat) (depth : Int) : Prop :=
  ∀ (a : Dir) (c cls : Int) (n : Nat) (p : Pos) (d : Dir) (B : Pos → Bool),
    Oracle a c cls n (some (p,d)) B → n ≤ k → coord a p < c+depth

theorem cuts_of_boundedDepth {s k depth} (cap : BoundedDepth k depth) (hd : 0 ≤ depth)
    (finite : FinitePaint s) : MinAdmissions s (k+1) depth := by
  intro a
  obtain ⟨m,hm,hb⟩ := finite_bound finite a
  refine ⟨m,?_⟩
  intro t c hc hreach
  have virgin (q : Pos) (hq : c ≤ coord a q) : s.board q = false := by
    cases e : s.board q with
    | false => rfl
    | true => have := hb q e; omega
  have hor := prefix_is_oracle a s c (by omega) virgin t
  have hpos : c ≤ coord a (run s t).pos := by omega
  simp only [active, hpos, ite_true] at hor
  apply Nat.le_of_not_gt
  intro small
  have := cap _ _ _ _ _ _ _ hor (by omega)
  omega

/-- Once unit drift is excluded, at least one oriented axis advances
    by two or more lattice units per translating period. -/
theorem large_coordinate {s o P v} (finite : FinitePaint s) (tr : Translates s o P v) :
    ∃ a, 2 ≤ coord a v := by
  apply Classical.byContradiction
  intro no
  have small (a : Dir) : coord a v < 2 := by
    apply Int.lt_of_not_ge
    exact fun h => no ⟨a,h⟩
  have hx := small .east
  have hx' := small .west
  have hy := small .north
  have hy' := small .south
  simp only [coord] at hx hx' hy hy'
  obtain ⟨_,px,py⟩ := tr.parity
  have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    apply Classical.byContradiction
    intro h
    exact tr.nonzero (Prod.ext (by simp_all) (by simp_all))
  exact no_unit_diagonal finite tr (by omega) (by omega)

theorem period_of_boundedDepth {s o P v k depth} (cap : BoundedDepth k depth)
    (hd : 0 ≤ depth) (finite : FinitePaint s) (tr : Translates s o P v) :
    8*k+4 ≤ P := by
  obtain ⟨a,ha⟩ := large_coordinate finite tr
  have h := slope_of_affine tr a _ (affine_of_admissions (cuts_of_boundedDepth cap hd finite) a)
  have hh := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*((k+1 : Nat):Int)-2 by omega)
  omega

end Highway.Crossing
