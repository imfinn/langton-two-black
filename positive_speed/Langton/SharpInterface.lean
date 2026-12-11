import Langton.SharpCore

namespace Langton.BoardUpper.Sharp

/-- A weighted automaton for finite lists of excursions, one alphabet
for each entry parity. State 1 is initial. State 0 absorbs invalid lists. -/
structure DFA where
  count : Bool → ℕ
  step : Bool → ℕ → Letter → ℕ
  inc : Bool → ℕ → Letter → ℤ
  H : Bool → ℕ → ℤ
  L : Bool → ℕ → ℤ

namespace DFA

variable (d : DFA)

def valid (p : Bool) (s : ℕ) : Prop := 0 < s ∧ s < d.count p

def read (d : DFA) (p : Bool) (s : ℕ) : Word → ℕ
  | [] => s
  | i :: w => d.read p (d.step p s i) w

def total (d : DFA) (p : Bool) (s : ℕ) : Word → ℤ
  | [] => 0
  | i :: w => d.inc p s i + d.total p (d.step p s i) w

def bridge (p : Bool) (s : ℕ) (y : Option Port) (x : Port) : ℕ :=
  match y with
  | none => s
  | some y => d.step (!p) s (y,x)

end DFA

abbrev Product := Bool → Mask → Option Port → ℕ → ℕ → ℕ → ℤ → ℤ → Prop

/-- Abstract numerical certificate. A product state reads the primary
word, its opposite-orientation shift, and the word emitted at the next
column. The two accumulators record primary minus emitted credit and primary credit.
The second lets a finite transient fit under a constant cutoff. -/
structure Checked (d : DFA) (P : Product) (unit cap slack cutoff : ℤ) : Prop where
  start : ∀ p, d.valid p 1 ∧ d.L p 1 ≥ 0 ∧ d.H p 1 ≤ 0
  dead : ∀ p s i, ¬ d.valid p s → d.step p s i = 0
  cover : ∀ p s, d.valid p s → d.L p s - d.H p s ≤ slack
  gain : ∀ p s i, d.valid p s → d.valid p (d.step p s i) →
    d.L p s + unit ≤ d.L p (d.step p s i) + d.inc p s i
  seed : ∀ p m, P p m none 1 1 1 0 0
  finish : ∀ p m y a b c X Y, P p m y a b c X Y →
    X + d.H p a - d.H (!p) c ≤ cap ∨ Y + d.H p a ≤ cutoff
  advance : ∀ p m y a b c X Y x z n u, P p m y a b c X Y →
    Single p m x true z n u →
    d.valid (!p) (d.bridge p b y x) → d.valid (!p) (d.read (!p) c u) →
    d.valid p (d.step p a (x,z)) ∧
    P p n (some z) (d.step p a (x,z)) (d.bridge p b y x) (d.read (!p) c u)
      (X + d.inc p a (x,z) - d.total (!p) c u) (Y + d.inc p a (x,z))

end Langton.BoardUpper.Sharp
