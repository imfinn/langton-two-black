import Langton.B92SourceLetter

/-! # B92 §1. A literal renewal grid in a native recording

All dates in V use the existing one-based endpoint convention. Indices on
the periodic lift are signed, so the time origin of a copy can be outside
the recording. Only the actual indicated interval is tested.
-/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

/-- A genuine tilted periodic signed motion. Every forward half is
realizable on a finite seed, with the origin translated to zero. -/
structure Motion where
  P : ℕ
  positive : 0 < P
  letter : ℤ → Dir × Bool
  path : ℤ → Point
  origin : path 0 = 0
  drift : Point
  tilted : ∀ col, axis col drift ≠ 0
  step : ∀ z, path (z+1) = path z + vec (letter (z+1)).1
  period : ∀ z, letter (z+P) = letter z
  moves : ∀ z, path (z+P) = path z + drift
  native : ∀ z : ℤ, ∃ c : State, FiniteInk c ∧ c.pos = 0 ∧
    ∀ n : ℕ, ((run c n).dir,read c n) = letter (z+n)

def Motion.Terminal (U : Motion) (z : ℤ) :=
  (U.letter z).2 = false ∧ ∀ t : ℤ, z < t → U.path t ≠ U.path z

abbrev Slots (m : ℕ) := Fin m → Bool → Fin m → ℤ

def tooth (U : Motion) (B : Fin m → Point) (q : Slots m)
    (j : Fin m) (col : Bool) (i : Fin m) : Point := B j + U.path (q j col i)

/-- Outer sites are indexed inside out, the teeth in order of writing.
True selects a column tooth X, false a row tooth Y. -/
structure Layout (m D : ℕ) (U : Motion) (o B : Fin m → Point) (q : Slots m) : Prop where
  progress : ∀ i i', i < i' → ∀ col,
    D < (axis col (o i') - axis col (o i)).natAbs ∧
    0 < (axis col (o i') - axis col (o i)) * axis col U.drift
  aligned : ∀ j col i, axis col (tooth U B q j col i) = axis col (o i)
  away : ∀ j col i a, D < sep (tooth U B q j col i) (o a)
  apart : ∀ j c i d a, (c,i) ≠ (d,a) →
    D < sep (tooth U B q j c i) (tooth U B q j d a)
  copies : (∀ j l c i, tooth U B q j c i = tooth U B q l c i) ∨
    ∀ j l, j ≠ l → ∀ c i d a, D < sep (tooth U B q j c i) (tooth U B q l d a)
  ordered : ∀ j c d i a, i < a → q j c i < q j d a
  terminal : ∀ j c i, U.Terminal (q j c i)
  phase : ∀ j l c i a, Int.ModEq (U.P : ℤ) (q j c i) (q l c a)

/-- One continuous interval, with L periods of context on each side.
Here u is the one-based date of lift index zero. -/
def Factor (c : State) (T L : ℕ) (U : Motion) (p : Point) (u : ℤ)
    (times : Bool → Fin m → ℤ) :=
  ∀ b i d a, ∀ z : ℤ, times b i - ↑(L*U.P) ≤ z → z ≤ times d a + ↑(L*U.P) →
    ∃ t : ℕ, t < T ∧ (t:ℤ)+1 = u+z ∧ (run c t).pos = p + U.path z ∧
      ((run c t).dir, read c t) = U.letter z

abbrev Teeth (m : ℕ) := Fin m → Bool → Fin m → V

def Encloses (L : ℕ) (I J : V) := I.w + L ≤ J.w ∧ J.r + L ≤ I.r

/-- The two lists within a block may cross each other. All conditions use
original dates and sites, including the signed factors. -/
structure Grid (c : State) (T m D L : ℕ) (S : Finset V) (U : Motion)
    (O : Fin m → V) (Vt : Teeth m) (B : Fin m → Point) (q : Slots m) (u : Fin m → ℤ) : Prop where
  outer : ∀ i, O i ∈ S
  inner : ∀ j b i, Vt j b i ∈ S
  geometry : Layout m D U (fun i => (O i).site) B q
  place : ∀ j b i, (Vt j b i).site = tooth U B q j b i
  dates : ∀ j b i, ((Vt j b i).w : ℤ) = u j + q j b i
  literal : ∀ j, Factor c T L U (B j) (u j) (q j)
  chain : ∀ i a, i < a → Encloses L (O a) (O i)
  contains : ∀ a j b i, Encloses L (O a) (Vt j b i)
  blocks : ∀ j l, j < l → ∀ b i d a, (Vt j b i).r + L ≤ (Vt l d a).w
  delayed : ∀ j b i d a, (Vt j b i).w + L ≤ (Vt j d a).r
  nested : ∀ j b i a, i < a → Encloses L (Vt j b i) (Vt j b a)
  spaced : ∀ j b i d a, (b,i) ≠ (d,a) →
    L ≤ (((Vt j b i).w : ℤ) - (Vt j d a).w).natAbs ∧
    L ≤ (((Vt j b i).r : ℤ) - (Vt j d a).r).natAbs
  /-- The entire padded factor is after every outer writer, before
  every payment in its block, and after all payments in prior blocks. -/
  padding : ∀ j b i,
    (∀ a, (O a).w + L*U.P < (Vt j b i).w) ∧
    (∀ d a, (Vt j b i).w + L*U.P < (Vt j d a).r) ∧
    (∀ k, k < j → ∀ d a, (Vt k d a).r + L*U.P < (Vt j b i).w)

def PatternB (c : State) (T m D L Q : ℕ) (S : Finset V) : Prop :=
  ∃ (U : Motion) (O : Fin m → V) (Vt : Teeth m), ∃ B q u,
    U.P ≤ Q ∧ Grid c T m D L S U O Vt B q u

end
end Langton.F63.B92
