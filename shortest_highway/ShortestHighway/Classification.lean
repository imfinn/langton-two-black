import ShortestHighway.Standard
import ShortestHighway.Geometry
import ShortestHighway.Speed
import ShortestHighway.Unit

namespace Highway

inductive Rotation where
  | id | ccw | half | cw
  deriving DecidableEq

def Rotation.pos : Rotation → Pos → Pos
  | .id, p => p
  | .ccw, p => (-p.2, p.1)
  | .half, p => (-p.1, -p.2)
  | .cw, p => (p.2, -p.1)

def Rotation.dir (r : Rotation) (d : Dir) : Dir :=
  match r with
  | .id => d
  | .ccw => d.turn true
  | .half => (d.turn true).turn true
  | .cw => d.turn false

private theorem rot_inj (r : Rotation) (d e : Dir) (h : r.dir d = r.dir e) : d = e := by
  cases r <;> cases d <;> cases e <;> first | rfl | contradiction

/-- Equality of future head motions up to spatial translation, proper rotation
    and time shift. A finite prefix may precede the periodic part. -/
def Standard (s : State) : Prop :=
  ∃ (start phase : Nat) (r : Rotation) (offset : Pos), ∀ n,
    (run s (start+n)).pos = add (r.pos (run standardSeed (phase+n)).pos) offset ∧
    (run s (start+n)).dir = r.dir (run standardSeed (phase+n)).dir

theorem standardSeed_standard : Standard standardSeed := by
  exact ⟨0,0,.id,(0,0),fun n => ⟨by simp [Rotation.pos, add], rfl⟩⟩

theorem standardSeed_direction (t : Nat) :
    (run standardSeed t).dir = (reference (t%104)).dir := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < 104
    · rw [Nat.mod_eq_of_lt ht]
      have matchFrame (n : Nat) (hn : n ≤ 104) :
          (run standardSeed n).dir = (reference n).dir :=
        (reference_dir n hn)
      exact matchFrame t (by omega)
    · have shift := standardSeed_translates.dir_shift (t-104)
      simp only [Nat.zero_add] at shift
      rw [show t-104+104 = t by omega] at shift
      rw [shift, ih (t-104) (by omega), show (t-104)%104 = t%104 by omega]

private theorem primitive :
    ∀ d : Fin 104, d.val ≠ 0 → ∃ i : Fin 104,
      (reference ((i.val+d.val)%104)).dir ≠ (reference i.val).dir := by
  decide +kernel

/-- Every translating period of a standard tail is a multiple of 104,
    even when the two supplied onset times differ. -/
theorem standard_period_dvd {s o P v} (h : Translates s o P v) (hw : Standard s) : 104 ∣ P := by
  obtain ⟨a, ph, r, off, matchPose⟩ := hw
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro bad
  obtain ⟨i, hi⟩ := primitive ⟨P%104, by omega⟩ bad
  let n := 104*(o+ph+1) - ph + i.val
  have hn : o ≤ a+n := by dsimp [n]; omega
  have hs := h.dir_shift (a+n-o)
  rw [show o+(a+n-o) = a+n by omega, Nat.add_assoc, (matchPose (n+P)).2, (matchPose n).2] at hs
  have he := rot_inj r _ _ hs
  simp only [standardSeed_direction] at he
  have i0 : (ph+n)%104 = i.val := by dsimp [n]; omega
  have i1 : (ph+(n+P))%104 = (i.val + P%104)%104 := by dsimp [n]; omega
  exact hi (by simpa only [i0,i1] using he)

/-- The precise consequence of the virgin half-plane enumeration used below.
    It is a named proposition, never installed as an axiom or an instance. -/
def DeepCutClassification : Prop :=
  ∀ s : State, FinitePaint s → ¬ Standard s → Crossing.FourteenAtDeepCuts s

theorem nonstandard_period_ge_108_of_cuts {s o P v} (finite : FinitePaint s)
    (tr : Translates s o P v) (cuts : Crossing.FourteenAtDeepCuts s) : 108 ≤ P := by
  apply Classical.byContradiction
  intro small
  have hx := Crossing.slope_of_fourteen tr cuts Dir.east
  have hnx := Crossing.slope_of_fourteen tr cuts Dir.west
  have hy := Crossing.slope_of_fourteen tr cuts Dir.north
  have hny := Crossing.slope_of_fourteen tr cuts Dir.south
  simp only [Crossing.coord] at hx hnx hy hny
  obtain ⟨_, px, py⟩ := tr.parity
  have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    apply Classical.byContradiction
    intro h
    exact tr.nonzero (Prod.ext (by simp_all) (by simp_all))
  exact no_unit_diagonal finite tr (by omega) (by omega)

/-- The extremal conclusion, with the remaining P36 premise explicit. -/
theorem shortest_of_deep_cut_classification (hc : DeepCutClassification) :
    (∃ s, FinitePaint s ∧ Translates s 0 104 (2,2) ∧ Standard s) ∧
    ∀ (s : State) (o P : Nat) (v : Pos), FinitePaint s → Translates s o P v →
      104 ≤ P ∧ (P = 104 → Standard s) ∧ (¬ Standard s → 108 ≤ P) := by
  refine ⟨⟨standardSeed, standardSeed_finite, standardSeed_translates, standardSeed_standard⟩, ?_⟩
  intro s o P v finite tr
  by_cases hw : Standard s
  · exact ⟨Nat.le_of_dvd tr.positive (standard_period_dvd tr hw), fun _ => hw, fun h => False.elim (h hw)⟩
  · have large := nonstandard_period_ge_108_of_cuts finite tr (hc s finite hw)
    exact ⟨by omega, by omega, fun _ => large⟩

end Highway
