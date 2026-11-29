import Langton.Core

namespace Langton

/-- Signed cardinal projections. All four directions are handled by one proof. -/
def project : Dir → Point →+ ℤ
  | .east => AddMonoidHom.fst ℤ ℤ
  | .west => -(AddMonoidHom.fst ℤ ℤ)
  | .north => AddMonoidHom.snd ℤ ℤ
  | .south => -(AddMonoidHom.snd ℤ ℤ)

theorem project_vec_bound (a d : Dir) :
    -1 ≤ project a (vec d) ∧ project a (vec d) ≤ 1 := by
  cases a <;> cases d <;> decide

def Admissible (a : Dir) (c : State) (F : ℤ) : Prop :=
  project a c.pos ≤ F ∧ ∀ z, c.board z = true → project a z ≤ F

/-- Include the original paint ceiling, not merely the original head. -/
def front (a : Dir) (c : State) (F : ℤ) : ℕ → ℤ
  | 0 => F
  | n+1 => max (front a c F n) (project a (run c (n+1)).pos)

theorem front_mono (a : Dir) (c : State) (F : ℤ) : Monotone (front a c F) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem head_le_front {a : Dir} {c : State} {F : ℤ}
    (ha : Admissible a c F) (n : ℕ) : project a (run c n).pos ≤ front a c F n := by
  cases n with
  | zero => exact ha.1
  | succ n => exact le_max_right _ _

theorem ink_le_front {a : Dir} {c : State} {F : ℤ}
    (ha : Admissible a c F) (n : ℕ) :
    ∀ z, (run c n).board z = true → project a z ≤ front a c F n := by
  induction n with
  | zero => exact ha.2
  | succ n ih =>
      intro z hz
      apply le_trans _ (le_max_left _ _)
      by_cases hp : z = (run c n).pos
      · rw [hp]
        exact head_le_front ha n
      · apply ih z
        simpa [run, step, hp] using hz

theorem virgin_at_strict_record {a : Dir} {c : State} {F : ℤ}
    (ha : Admissible a c F) (n : ℕ)
    (hr : front a c F n < project a (run c (n+1)).pos) :
    Virgin (project a) (run c (n+1)) := by
  intro z hz
  cases hb : (run c (n+1)).board ((run c (n+1)).pos + z) with
  | false => rfl
  | true =>
      exfalso
      let y := (run c (n+1)).pos + z
      have hy : (run c (n+1)).board y = true := hb
      have hupper : project a y ≤ front a c F n := by
        by_cases hypos : y = (run c n).pos
        · rw [hypos]
          exact head_le_front ha n
        · apply ink_le_front ha n y
          simpa [run, step, hypos] using hy
      dsimp [y] at hupper
      rw [map_add] at hupper
      omega

theorem project_step (a : Dir) (c : State) (n : ℕ) :
    -1 ≤ project a (run c (n+1)).pos - project a (run c n).pos ∧
    project a (run c (n+1)).pos - project a (run c n).pos ≤ 1 := by
  have hb := project_vec_bound a (turn (read c n) (run c n).dir)
  have hs : (run c (n+1)).pos = (run c n).pos +
      vec (turn (read c n) (run c n).dir) := rfl
  rw [hs, map_add]
  omega

theorem front_upper {a : Dir} {c : State} {F : ℤ}
    (ha : Admissible a c F) (n : ℕ) : front a c F n ≤ F+(n:ℤ) := by
  induction n with
  | zero => simp [front]
  | succ n ih =>
      have hp := head_le_front ha n
      have hs := (project_step a c n).2
      change max (front a c F n) (project a (run c (n+1)).pos) ≤ F+((n+1:ℕ):ℤ)
      push_cast
      exact max_le (by omega) (by omega)

/-- We use one admissible signed-axis window of a nontranslator.
The counting argument only needs an upper ink ceiling along that axis;
finite support is recovered as a sufficient condition at the final theorem. -/
structure Window where
  axis : Dir
  start : State
  ceiling : ℤ
  admissible : Admissible axis start ceiling
  nontranslator : ¬ EventuallyTranslating start

def Window.H (w : Window) := front w.axis w.start w.ceiling

def Window.q (w : Window) (n : ℕ) : ℤ := project w.axis (run w.start n).pos

def gain (w : Window) (n : ℕ) : ℝ := ((w.H n - w.ceiling : ℤ) : ℝ)

def deepSteps (w : Window) (n b : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i =>
    w.q (i+1) = w.q i - 1 ∧ (b:ℤ) ≤ w.H (i+1) - w.q (i+1)

def deep (w : Window) (n b : ℕ) : ℝ := ((deepSteps w n b).card : ℝ)

theorem gain_nonneg (w : Window) (n : ℕ) : 0 ≤ gain w n := by
  have h := front_mono w.axis w.start w.ceiling (Nat.zero_le n)
  change w.ceiling ≤ w.H n at h
  unfold gain
  exact_mod_cast (sub_nonneg.mpr h)

theorem gain_le (w : Window) (n : ℕ) : gain w n ≤ (n:ℝ) := by
  have h := front_upper w.admissible n
  have h' : w.H n - w.ceiling ≤ (n:ℤ) := by
    change w.H n ≤ w.ceiling + (n:ℤ) at h
    omega
  unfold gain
  exact_mod_cast h'

theorem deep_nonneg (w : Window) (n b : ℕ) : 0 ≤ deep w n b := by
  unfold deep
  positivity

theorem deep_le (w : Window) (n b : ℕ) : deep w n b ≤ (n:ℝ) := by
  have hs : deepSteps w n b ⊆ Finset.range n := Finset.filter_subset _ _
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  unfold deep
  exact_mod_cast hc

/-- Actual suffix, never a spliced trajectory. -/
def Window.suffix (w : Window) (u : ℕ) : Window where
  axis := w.axis
  start := run w.start u
  ceiling := w.H u
  admissible := ⟨head_le_front w.admissible u, ink_le_front w.admissible u⟩
  nontranslator := by
    rintro ⟨t, P, D, h⟩
    apply w.nontranslator
    refine ⟨u+t, P, D, ?_⟩
    simpa [run_add] using h

theorem suffix_front (w : Window) (u v : ℕ) : (w.suffix u).H v = w.H (u+v) := by
  induction v with
  | zero => simp [Window.H, Window.suffix, front]
  | succ v ih =>
      change max ((w.suffix u).H v) (project w.axis (run (run w.start u) (v+1)).pos) =
        w.H (u+(v+1))
      rw [ih, ← run_add, Nat.add_succ]
      rfl

/-- A reusable local accounting fact: a length-N block containing a
head with drawdown > N cannot contain any strict frontier gain. -/
theorem deep_block_flat (q H : ℕ → ℤ) (u v t N b : ℕ)
    (hmono : Monotone H)
    (hattain : ∀ u v, u ≤ v → H u < H v → ∃ j, u < j ∧ j ≤ v ∧ q j = H v)
    (hlip : ∀ i j : ℕ, i ≤ j → -((j : ℤ) - (i : ℤ)) ≤ q j - q i ∧
      q j - q i ≤ (j : ℤ) - (i : ℤ))
    (hut : u ≤ t) (htv : t ≤ v) (hwidth : v-u ≤ N)
    (hdeep : (b:ℤ) ≤ H t-q t) (hb : N < b) : H u = H v := by
  have huv : u ≤ v := by omega
  apply le_antisymm (hmono huv)
  apply le_of_not_gt
  intro h
  obtain ⟨j, hju, hjv, hqj⟩ := hattain u v huv h
  have htop := hmono htv
  by_cases hjt : j ≤ t
  · have hs := (hlip j t hjt).1
    omega
  · have hs := (hlip t j (by omega)).2
    omega

/-- Finite record count. The deep steps account for attained levels after
allowing for the top band, late reads, slow first passages, and clean words. -/
def RecordCountObligation : Prop :=
  ∀ (w : Window) (n b k : ℕ), 0 < b → 0 < k →
    (k:ℝ)*gain w n ≤ (k:ℝ)*(deep w n b + ((b+k+4*2^k:ℕ):ℝ)) + (b:ℝ)*(n:ℝ)

/-- Finite accounting estimate for fixed-length blocks.
The hypothesis bounds every actual nontranslating length-N window. -/
def FixedBlockObligation : Prop :=
  ∀ (N : ℕ) (A D : ℝ), 0 < N → 0 ≤ A → 0 < D →
    (∀ w : Window, D*gain w N ≤ A*(N:ℝ)) →
    ∀ (w : Window) (n b : ℕ), N < b →
      D*gain w n ≤ A*((n:ℝ)-deep w n b)+D*(N:ℝ)

end Langton
