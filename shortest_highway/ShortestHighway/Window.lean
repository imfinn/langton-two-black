import ShortestHighway.Speed

/-! Finite clock and inlet-row bounds needed only for *short translators*.
They follow from the translated motion and apply after its onset. -/
namespace Highway.Crossing

/-- Change in an oriented coordinate over n steps from clock t. -/
def delta (a : Dir) (s : State) (t n : Nat) : Int :=
  coord a (run s (t+n)).pos - coord a (run s t).pos

private theorem move_bounds (a d : Dir) (p : Pos) :
    (coord a p - coord a (d.move p)) + (coord (a.turn true) (d.move p)-coord (a.turn true) p) ≤ 1 ∧
    (coord a p - coord a (d.move p)) - (coord (a.turn true) (d.move p)-coord (a.turn true) p) ≤ 1 := by
  cases a <;> cases d <;> simp [coord,Dir.turn,Dir.move] <;> omega

private theorem partial_bounds (a : Dir) (s : State) (t n : Nat) :
    -delta a s t n + delta (a.turn true) s t n ≤ (n:Int) ∧
    -delta a s t n - delta (a.turn true) s t n ≤ (n:Int) := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    have h := move_bounds a (run s (t+n+1)).dir (run s (t+n)).pos
    have hm : (run s (t+n+1)).dir.move (run s (t+n)).pos = (run s (t+n+1)).pos := rfl
    rw [hm] at h
    simp only [delta,←Nat.add_assoc,Int.natCast_succ] at ih ⊢
    omega

private theorem one_axis (a : Dir) (s : State) : coord a s.pos - coord a (step s).pos ≤ 1 := by
  obtain ⟨p,d,B⟩ := s
  cases a <;> cases d <;> cases h : B p <;> simp [step,coord,Dir.turn,Dir.move,h] <;> omega

private theorem pair_axis (a : Dir) (s : State) : coord a s.pos - coord a (step (step s)).pos ≤ 1 := by
  let d := (step s).dir
  have h1 : (step s).pos = d.move s.pos := rfl
  have h2 : (step (step s)).pos = (d.turn ((step s).board (step s).pos)).move (step s).pos := rfl
  rw [h2,h1]
  cases a <;> cases d <;> cases (step s).board _ <;> simp [coord,Dir.turn,Dir.move] <;> omega

private theorem axis_bounds (a : Dir) (s : State) (t n : Nat) :
    -2*delta a s t n ≤ (n:Int)+1 := by
  match n with
  | 0 => simp [delta]
  | 1 => have h := one_axis a (run s t)
         change coord a (run s t).pos - coord a (run s (t+1)).pos ≤ 1 at h
         simp only [delta]; omega
  | n+2 =>
    have h := pair_axis a (run s (t+n))
    change coord a (run s (t+n)).pos - coord a (run s (t+n+2)).pos ≤ 1 at h
    have ih := axis_bounds a s t n
    simp only [delta,←Nat.add_assoc,Int.natCast_add,Int.cast_ofNat_Int] at ih ⊢
    omega

private theorem shifted_coordinate {s o P v} (tr : Translates s o P v)
    (a : Dir) (t k : Nat) (ht : o ≤ t) :
    coord a (run s (t+k*P)).pos = coord a (run s t).pos + (k:Int)*coord a v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have shift := tr.pos_shift (t + k*P - o)
    rw [show o+(t+k*P-o) = t+k*P by omega] at shift
    rw [Nat.succ_mul, ←Nat.add_assoc, shift]
    have addc (p v : Pos) : coord a (add p v) = coord a p + coord a v := by
      cases a <;> simp [coord,add,Int.neg_add]
    rw [addc,ih]
    simp [Int.add_mul,Int.add_assoc]

private theorem delta_split {s o P v} (tr : Translates s o P v) (a : Dir)
    (t n : Nat) (ht : o ≤ t) :
    delta a s t n = ((n/P : Nat) : Int)*coord a v + delta a s t (n%P) := by
  have h := shifted_coordinate tr a (t+n%P) (n/P) (by omega)
  have eq : t+n%P+n/P*P = t+n := by
    rw [Nat.mul_comm (n/P) P,Nat.add_assoc,Nat.mod_add_div]
  rw [eq] at h
  simp only [delta]
  omega

/-- For a dominant advancing axis, the transverse displacement between mature
poses is bounded by the forward displacement plus the remainder modulo P.
At a single seam the inlet rows differ by at most P−1. -/
theorem transverse_window {s o P v} (tr : Translates s o P v) (a : Dir)
    (dominant : -coord a v ≤ coord (a.turn true) v ∧ coord (a.turn true) v ≤ coord a v)
    (t n : Nat) (ht : o ≤ t) :
    -delta a s t n - ((n%P : Nat) : Int) ≤ delta (a.turn true) s t n ∧
      delta (a.turn true) s t n ≤ delta a s t n + ((n%P : Nat) : Int) := by
  rw [delta_split tr a t n ht, delta_split tr (a.turn true) t n ht]
  have h := partial_bounds a s t (n%P)
  have hq : (0:Int) ≤ ((n/P : Nat) : Int) := Int.natCast_nonneg _
  have lo := Int.mul_le_mul_of_nonneg_left dominant.1 hq
  have hi := Int.mul_le_mul_of_nonneg_left dominant.2 hq
  rw [Int.mul_neg] at lo
  omega

/-- For a candidate P≤104 advancing by at least two units per block, every
mature pair at the same seam is at most 2,807 ticks apart. A later pose at a
depth of exactly 61 is reached within 5,927 ticks of the earlier seam pose. -/
theorem short_clock_window {s o P v} (tr : Translates s o P v) (a : Dir)
    (short : P ≤ 104) (advance : 2 ≤ coord a v) (t n : Nat) (ht : o ≤ t) :
    (delta a s t n = 0 → n ≤ 2807) ∧ (delta a s t n = 61 → n ≤ 5927) := by
  have h := delta_split tr a t n ht
  have rem := Nat.mod_lt n tr.positive
  have gap := axis_bounds a s t (n%P)
  have hq : (0:Int) ≤ ((n/P : Nat) : Int) := Int.natCast_nonneg _
  have mul := Int.mul_le_mul_of_nonneg_left advance hq
  have decomp := Nat.mod_add_div n P
  have bound := Nat.mul_le_mul_right (n/P) short
  constructor <;> intro hd <;> rw [hd] at h <;> omega

/-- The entire part of a short candidate's run from an inlet up through its
first depth-61 hit fits in fixed coordinates relative to that inlet. Entries
on the seam have a tighter row range. The inequalities also apply to every
other mature segment whose endpoint satisfies the same depth condition. -/
theorem short_strip {s o P v} (tr : Translates s o P v) (a : Dir)
    (short : P ≤ 104) (advance : 2 ≤ coord a v)
    (dominant : -coord a v ≤ coord (a.turn true) v ∧ coord (a.turn true) v ≤ coord a v)
    (t n : Nat) (mature : o ≤ t)
    (shallow : delta a s t n ≤ 61) :
    n ≤ 5927 ∧ (-164 ≤ delta (a.turn true) s t n ∧ delta (a.turn true) s t n ≤ 164) ∧
    (delta a s t n = 0 →
      n ≤ 2807 ∧ -103 ≤ delta (a.turn true) s t n ∧ delta (a.turn true) s t n ≤ 103) := by
  have transverse := transverse_window tr a dominant t n mature
  have rem := Nat.mod_lt n tr.positive
  have split := delta_split tr a t n mature
  have gap := axis_bounds a s t (n%P)
  have mul := Int.mul_le_mul_of_nonneg_left advance (Int.natCast_nonneg (n/P))
  have decomp := Nat.mod_add_div n P
  have bound := Nat.mul_le_mul_right (n/P) short
  have clock := short_clock_window tr a short advance t n mature
  refine ⟨by omega, ⟨by omega, by omega⟩, fun eq => ⟨clock.1 eq, by omega, by omega⟩⟩

end Highway.Crossing
