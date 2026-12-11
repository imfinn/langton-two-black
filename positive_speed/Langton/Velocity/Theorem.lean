import Langton.Velocity.Rate

namespace Langton.Velocity

def Cell.spin (p : Cell) : Cell := ⟨p.y,-p.x⟩
def Cell.unspin (p : Cell) : Cell := ⟨-p.y,p.x⟩

@[simp] theorem Cell.spin_unspin (p : Cell) : p.unspin.spin = p := by
  cases p; simp [Cell.spin,Cell.unspin]
@[simp] theorem Cell.unspin_spin (p : Cell) : p.spin.unspin = p := by
  cases p; simp [Cell.spin,Cell.unspin]
@[simp] theorem Cell.spin_add (p q : Cell) : (p.add q).spin = p.spin.add q.spin := by
  cases p; cases q; simp [Cell.spin,Cell.add,Int.add_comm]

def Heading.spin (h : Heading) : Heading := h.turn false

theorem Heading.spin_injective : Function.Injective Heading.spin := by
  intro h h' hh
  cases h <;> cases h' <;> simp [Heading.spin,Heading.turn] at hh ⊢

@[simp] theorem Heading.spin_turn (h : Heading) (b : Bool) : (h.turn b).spin = h.spin.turn b := by
  cases h <;> cases b <;> rfl

@[simp] theorem Heading.spin_delta (h : Heading) : h.delta.spin = h.spin.delta := by
  cases h <;> decide

def rotate (s : State) : State :=
  ⟨s.pos.spin,s.head.spin,fun q => s.black q.unspin⟩

@[simp] theorem rotate_read (s : State) : read (rotate s) = read s := by simp [rotate,read]

private theorem state_components {a b : State} (hp : a.pos = b.pos) (hh : a.head = b.head)
    (hb : ∀ q, a.black q = b.black q) : a = b := by
  cases a; cases b
  simp only [State.mk.injEq]
  exact ⟨hp,hh,funext hb⟩

theorem rotate_step (s : State) : rotate (step s) = step (rotate s) := by
  apply state_components
  · simp only [rotate,step, Cell.spin_add, Heading.spin_delta, Heading.spin_turn, rotate_read]
    change s.pos.spin.add (s.head.spin.turn (read s)).delta =
      s.pos.spin.add (s.head.spin.turn (read (rotate s))).delta
    rw [rotate_read]
  · change (s.head.turn (read s)).spin = s.head.spin.turn (read (rotate s))
    simp
  · intro q
    have hc : q.unspin = s.pos ↔ q = s.pos.spin := by
      constructor
      · intro h
        have h' := congrArg Cell.spin h
        simpa using h'
      · intro h
        rw [h,Cell.unspin_spin]
    change (if q.unspin = s.pos then !(s.black q.unspin) else s.black q.unspin) =
      (if q = s.pos.spin then !(s.black q.unspin) else s.black q.unspin)
    simp only [hc]

theorem rotate_run (s : State) (n : Nat) : rotate (run s n) = run (rotate s) n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [run_succ,run_succ,rotate_step,ih]

theorem finite_rotate {s : State} (h : FiniteSeed s) : FiniteSeed (rotate s) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B, ?_⟩
  intro q hq
  have ht := hB q.unspin hq
  rw [and_comm]
  simpa [Cell.unspin] using ht

theorem translating_of_rotate {s : State} (h : Translating (rotate s)) : Translating s := by
  obtain ⟨T,P,d,hP,hd,h⟩ := h
  refine ⟨T,P,d.unspin,hP,?_,?_⟩
  · intro he
    have hp := congrArg Cell.spin he
    apply hd
    simpa only [Cell.spin_unspin, show Cell.spin ⟨0,0⟩ = ⟨0,0⟩ by decide] using hp
  · intro n
    obtain ⟨hp,hh,hb⟩ := h n
    rw [← rotate_run, ← rotate_run] at hp hh hb
    change (run s (T+n+P)).pos.spin = (run s (T+n)).pos.spin.add d at hp
    have h' := congrArg Cell.unspin hp
    refine ⟨?_,Heading.spin_injective hh,by simpa using hb⟩
    have h'' : ((run s (T+n)).pos.add d.unspin).spin =
      (run s (T+n)).pos.spin.add d := by simp
    rw [← h'', Cell.unspin_spin, Cell.unspin_spin] at h'
    exact h'

private theorem ceiling_of_finite {s : State} (h : FiniteSeed s) : ∃ F, Ceiling s F := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max (B:Int) s.pos.x,le_max_right _ _,?_⟩
  intro q hq
  cases hb : s.black q
  · rfl
  · have hh := (hB q hb).1
    have hlt : (B:Int) < q.x := lt_of_le_of_lt (le_max_left _ _) hq
    omega

theorem upper_coordinate_sublinear {s : State} (hf : FiniteSeed s) (hnt : ¬ Translating s)
    (k : Nat) : ∃ N, ∀ n ≥ N, (k:Int)*((run s n).pos.x - s.pos.x) ≤ (n:Int) := by
  obtain ⟨F,hF⟩ := ceiling_of_finite hf
  obtain ⟨N,hN⟩ := frontier_sublinear (2*k)
  let C := (F-s.pos.x).toNat
  have hFC : (C:Int) = F-s.pos.x := Int.toNat_of_nonneg (by have := hF.1; omega)
  refine ⟨max N (2*(k*C)), ?_⟩
  intro n hn
  have hng := hN s F n hF hnt (le_of_max_le_left hn)
  have hnc : 2*(k*C) ≤ n := le_of_max_le_right hn
  have hb := (roof_valid hF n).1
  have hg := gain_cast s F n
  have hp : (run s n).pos.x-s.pos.x ≤ (gain s F n:Int)+(C:Int) := by omega
  have hprod := mul_le_mul_of_nonneg_left hp (by positivity : (0:Int) ≤ (k:Int))
  rw [Int.mul_add] at hprod
  have hl : 2*((k:Int)*(gain s F n:Int)) ≤ (n:Int) := by
    exact_mod_cast (show 2*(k*gain s F n) ≤ n from by simpa [Nat.mul_assoc] using hng)
  have hr : 2*((k:Int)*(C:Int)) ≤ (n:Int) := by exact_mod_cast hnc
  omega

private theorem nat_weighted_abs (k n : Nat) (z : Int)
    (h : (k:Int)*z ≤ n) (h' : (k:Int)*(-z) ≤ n) :
    k*z.natAbs ≤ n := by
  have goal : (k:Int)*(z.natAbs:Int) ≤ (n:Int) := by
    by_cases hz : 0 ≤ z
    · simpa [Int.natAbs_of_nonneg hz] using h
    · have hz' : 0 ≤ -z := by omega
      have hs := Int.natAbs_of_nonneg hz'
      rw [Int.natAbs_neg] at hs
      simpa only [hs] using h'
  exact_mod_cast goal

/-- For a finite seed that never becomes a translator, escape divided by
    time tends to zero. This is the reciprocal-integer formulation, with
    both coordinate absolute values bounded simultaneously. -/
theorem sublinear_of_not_translating {s : State} (hf : FiniteSeed s)
    (hnt : ¬ Translating s) : SublinearEscape s := by
  intro k
  have hnt1 : ¬ Translating (rotate s) := fun h => hnt (translating_of_rotate h)
  have hnt2 : ¬ Translating (rotate (rotate s)) := fun h => hnt1 (translating_of_rotate h)
  have hnt3 : ¬ Translating (rotate (rotate (rotate s))) := fun h => hnt2 (translating_of_rotate h)
  obtain ⟨N0,h0⟩ := upper_coordinate_sublinear hf hnt k
  obtain ⟨N1,h1⟩ := upper_coordinate_sublinear (finite_rotate hf) hnt1 k
  obtain ⟨N2,h2⟩ := upper_coordinate_sublinear (finite_rotate (finite_rotate hf)) hnt2 k
  obtain ⟨N3,h3⟩ := upper_coordinate_sublinear
    (finite_rotate (finite_rotate (finite_rotate hf))) hnt3 k
  refine ⟨max (max N0 N1) (max N2 N3), ?_⟩
  intro n hn
  have a := h0 n (by exact le_of_max_le_left (le_of_max_le_left hn))
  have b := h1 n (by exact le_of_max_le_right (le_of_max_le_left hn))
  have c := h2 n (by exact le_of_max_le_left (le_of_max_le_right hn))
  have d := h3 n (by exact le_of_max_le_right (le_of_max_le_right hn))
  rw [← rotate_run] at b
  rw [← rotate_run, ← rotate_run] at c
  rw [← rotate_run, ← rotate_run, ← rotate_run] at d
  simp only [rotate, Cell.spin, Int.neg_neg] at b c d
  have negX : -((run s n).pos.x-s.pos.x) = -(run s n).pos.x - (-s.pos.x) := by omega
  have negY : -((run s n).pos.y-s.pos.y) = -(run s n).pos.y - (-s.pos.y) := by omega
  exact ⟨nat_weighted_abs k n _ a (negX.symm ▸ c),
    nat_weighted_abs k n _ b (negY.symm ▸ d)⟩

/-- Positive upper escape speed means that some reciprocal integer rate
    is exceeded at arbitrarily late times in at least one coordinate.
    Equivalently, the upper speed in the sup norm is strictly positive. -/
def PositiveUpperSpeed (s : State) : Prop :=
  ∃ k : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
    (n < k*((run s n).pos.x - s.pos.x).natAbs ∨
      n < k*((run s n).pos.y - s.pos.y).natAbs)

/-- Finite-seed positive upper escape speed forces eventual translation.
    No assertion about its minimal period is made. -/
theorem positive_speed_forces_translation {s : State} (hf : FiniteSeed s)
    (hv : PositiveUpperSpeed s) : Translating s := by
  apply Classical.byContradiction
  intro hnt
  obtain ⟨k,hk⟩ := hv
  obtain ⟨N,hN⟩ := sublinear_of_not_translating hf hnt k
  obtain ⟨n,hn,hv⟩ := hk N
  have hh := hN n hn
  omega

#print axioms sublinear_of_not_translating
#print axioms positive_speed_forces_translation

end Langton.Velocity
