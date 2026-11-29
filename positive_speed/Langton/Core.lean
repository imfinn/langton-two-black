import Mathlib

/-! Exact classical turn/flip/move rule.
The board is a function to Bool so that relative-board equality can be
stated cleanly. Finite support is a separate hypothesis on starting states.
No assumption of periodicity of the complete black board is made. -/

namespace Langton

abbrev Point := ℤ × ℤ

inductive Dir where
  | east | north | west | south
  deriving DecidableEq, Fintype, Repr

def left : Dir → Dir
  | .east => .north | .north => .west | .west => .south | .south => .east

def right : Dir → Dir
  | .east => .south | .south => .west | .west => .north | .north => .east

def vec : Dir → Point
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

def turn (b : Bool) (h : Dir) : Dir := if b then left h else right h

structure State where
  board : Point → Bool
  pos : Point
  dir : Dir

def FiniteInk (c : State) : Prop := Set.Finite {z : Point | c.board z = true}

def step (c : State) : State :=
  let h := turn (c.board c.pos) c.dir
  ⟨fun z => if z = c.pos then !(c.board z) else c.board z,
    c.pos + vec h, h⟩

def run (c : State) : ℕ → State
  | 0 => c
  | n+1 => step (run c n)

theorem run_add (c : State) (a b : ℕ) :
    run c (a+b) = run (run c a) b := by
  induction b with
  | zero => simp [run]
  | succ b ih => simpa [Nat.add_succ, run] using congrArg step ih

def read (c : State) (n : ℕ) : Bool := (run c n).board (run c n).pos

def relPos (c : State) (n : ℕ) : Point := (run c n).pos - c.pos

def relInk (c : State) (n : ℕ) (z : Point) : Bool :=
  (run c n).board (c.pos + z)

def Prefix (c d : State) (n : ℕ) : Prop :=
  (∀ i ≤ n, relPos c i = relPos d i ∧ (run c i).dir = (run d i).dir) ∧
  (∀ i < n, read c i = read d i)

theorem relPos_shift (c : State) (P j : ℕ) :
    relPos c (P+j) = relPos c P + relPos (run c P) j := by
  unfold relPos
  rw [run_add]
  abel

theorem relInk_succ (c : State) (n : ℕ) (z : Point) :
    relInk c (n+1) z =
      if z = relPos c n then !(relInk c n z) else relInk c n z := by
  have heq : c.pos + z = (run c n).pos ↔ z = relPos c n := by
    constructor
    · intro h
      unfold relPos
      rw [← h]
      abel
    · intro h
      rw [h]
      unfold relPos
      abel
  simp only [relInk, run, step, heq]

theorem relInk_eq_of_history (c d : State) (z : Point) (n : ℕ)
    (hinit : relInk c 0 z = relInk d 0 z)
    (hpos : ∀ i < n, relPos c i = relPos d i) :
    relInk c n z = relInk d n z := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
      have hprev := ih (fun i hi => hpos i (by omega))
      rw [relInk_succ, relInk_succ, hpos n (by omega), hprev]

theorem read_eq_relInk (c : State) (n : ℕ) :
    read c n = relInk c n (relPos c n) := by
  have hp : c.pos + relPos c n = (run c n).pos := by
    unfold relPos
    abel
  simp [read, relInk, hp]

theorem next_relPos (c : State) (n : ℕ) :
    relPos c (n+1) = relPos c n + vec (turn (read c n) (run c n).dir) := by
  simp only [relPos, run, step, read]
  abel

theorem next_dir (c : State) (n : ℕ) :
    (run c (n+1)).dir = turn (read c n) (run c n).dir := rfl

theorem Prefix.mono {c d : State} {m n : ℕ} (h : Prefix c d n)
    (hmn : m ≤ n) : Prefix c d m :=
  ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩

theorem Prefix.extend {c d : State} {n : ℕ} (h : Prefix c d n)
    (hr : read c n = read d n) : Prefix c d (n+1) := by
  have hnow := h.1 n (le_refl n)
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases hi' : i ≤ n
    · exact h.1 i hi'
    · have : i = n+1 := by omega
      subst i
      rw [next_relPos, next_relPos, next_dir, next_dir, hnow.1, hnow.2, hr]
      exact ⟨rfl, rfl⟩
  · intro i hi
    by_cases hi' : i < n
    · exact h.2 i hi'
    · have : i = n := by omega
      subst i
      exact hr

theorem prefix_of_word (c d : State) (k : ℕ)
    (hh : c.dir = d.dir) (hw : ∀ i < k, read c i = read d i) : Prefix c d k := by
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro i hi
        have : i = 0 := by omega
        subst i
        simp [relPos, run, hh]
      · intro i hi
        omega
  | succ k ih =>
      exact (ih (fun i hi => hw i (by omega))).extend (hw k (by omega))

/-- All cells on or forward of the head's projected level are white. -/
def Virgin (π : Point →+ ℤ) (c : State) : Prop :=
  ∀ z : Point, 0 ≤ π z → c.board (c.pos + z) = false

def TranslatesFrom (c : State) (P : ℕ) (D : Point) : Prop :=
  0 < P ∧ D ≠ 0 ∧ ∀ j : ℕ,
    (run c (P+j)).pos = (run c j).pos + D ∧
    (run c (P+j)).dir = (run c j).dir ∧
    read c (P+j) = read c j

def EventuallyTranslating (c : State) : Prop :=
  ∃ t P : ℕ, ∃ D : Point, TranslatesFrom (run c t) P D

/-- The overlapping-prefix fresh-record pumping lemma, from Wave 16.
    The proof makes no assumption that k ≤ P. -/
theorem fresh_pump (π : Point →+ ℤ) (c : State) (P k : ℕ)
    (hP : 0 < P) (hD : 0 < π (relPos c P))
    (hvir₀ : Virgin π c) (hvir₁ : Virgin π (run c P))
    (hp : Prefix c (run c P) k)
    (ha : ∀ j, k ≤ j → j < k+P → 0 ≤ π (relPos c j)) :
    TranslatesFrom c P (relPos c P) := by
  have H : ∀ n : ℕ, Prefix c (run c P) n ∧
      (k ≤ n → 0 ≤ π (relPos c n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have pre : Prefix c (run c P) n := by
        cases n with
        | zero => exact hp.mono (Nat.zero_le k)
        | succ m =>
          have hm := ih m (by omega)
          apply hm.1.extend
          by_cases hmk : m < k
          · exact hp.2 m hmk
          · have hf : 0 ≤ π (relPos c m) := hm.2 (by omega)
            have heq := (hm.1.1 m (le_refl m)).1
            have hi₀ : relInk c 0 (relPos c m) = false := hvir₀ _ hf
            have hi₁ : relInk (run c P) 0 (relPos c m) = false := hvir₁ _ hf
            have hread := relInk_eq_of_history c (run c P) (relPos c m) m
              (hi₀.trans hi₁.symm) (fun i hi => (hm.1.1 i (by omega)).1)
            rw [read_eq_relInk, read_eq_relInk, ← heq]
            exact hread
      refine ⟨pre, ?_⟩
      intro hkn
      by_cases hn : n < k+P
      · exact ha n hkn hn
      · let j := n-P
        have hj : j < n := by dsimp [j]; omega
        have hkj : k ≤ j := by dsimp [j]; omega
        have hn' : n = P+j := by dsimp [j]; omega
        have hs : relPos c n = relPos c P + relPos (run c P) j := by
          rw [hn', relPos_shift]
        have hj' := ih j hj
        have hpos := (hj'.1.1 j (le_refl j)).1
        rw [hs, ← hpos, map_add]
        exact add_nonneg (le_of_lt hD) (hj'.2 hkj)
  refine ⟨hP, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hD
    exact (lt_irrefl 0) hD
  · intro j
    have h := (H (j+1)).1
    have hpos := (h.1 j (by omega)).1
    have hdir := (h.1 j (by omega)).2
    have hread := h.2 j (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [run_add]
      unfold relPos at hpos ⊢
      -- Cancellation in the product additive group.
      calc
        (run (run c P) j).pos = relPos (run c P) j + (run c P).pos := by
          unfold relPos
          abel
        _ = (run c j).pos + ((run c P).pos - c.pos) := by
          -- hpos is the normalized equality of head coordinates.
          have h' : relPos (run c P) j = (run c j).pos - c.pos := hpos.symm
          rw [h']
          abel
    · rw [run_add]
      exact hdir.symm
    · unfold read at hread ⊢
      rw [run_add]
      exact hread.symm

end Langton
