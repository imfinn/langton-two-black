import Langton.Markers

/-!
A checked finite-set representation for computing the exact wave census.
An extra leading one in the code distinguishes words of different lengths.
-/

namespace Langton.Markers

namespace Census

def code : List Bool → ℕ
  | [] => 1
  | b :: w => b.toNat + 2 * code w

private theorem code_pos (w : List Bool) : 0 < code w := by
  induction w with
  | nil => exact Nat.one_pos
  | cons b w ih => rw [code]; omega

theorem code_injective : Function.Injective code := by
  intro w
  induction w with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons a v => have := code_pos v; rw [code, code] at h; omega
  | cons b w ih =>
    intro v h
    cases v with
    | nil => have := code_pos w; rw [code, code] at h; omega
    | cons a v =>
      rw [code, code] at h
      cases a <;> cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
        first | omega | exact congrArg _ (ih (by omega))

def flags : List (List Bool) → ℕ
  | [] => 0
  | w :: ws => (2 ^ code w) ||| flags ws

theorem flag_iff (w : List Bool) (ws : List (List Bool)) :
    (flags ws).testBit (code w) = true ↔ w ∈ ws := by
  induction ws with
  | nil => simp [flags]
  | cons a ws ih =>
    rw [flags, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, code_injective.eq_iff, ih, List.mem_cons]
    rw [eq_comm (a := a)]

theorem flags_append (a b : List (List Bool)) :
    flags (a ++ b) = flags a ||| flags b := by
  induction a with
  | nil => simp [flags]
  | cons x xs ih => rw [List.cons_append, flags, flags, ih, Nat.or_assoc]

def waveTen (i : ℕ) := window waveBit i 10

def badPositions := (List.range 2752).filter (fun i => !legal (waveTen i))

def badWords := badPositions.map waveTen

def standardFlags : ℕ := 0x12004000000020400001000000202080010041010000000003300000100000408000800400000010000200200010200000008000000004fc500000000014200000000001120424000004001002002000000000001000200008800001800000141800810010000000100a0040018824100010420699012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem standard_check : flags standardTens = standardFlags := by decide +kernel

theorem legal_bit (w : List Bool) : legal w = standardFlags.testBit (code w) := by
  apply Bool.eq_iff_iff.mpr
  rw [← standard_check, flag_iff, legal, List.contains_iff_mem]

def block (start len : ℕ) : ℕ × ℕ :=
  let bad := (List.range' start len).filter (fun i => !standardFlags.testBit (code (waveTen i)))
  (bad.length, flags (bad.map waveTen))

def merge (a b : ℕ × ℕ) := (a.1 + b.1, a.2 ||| b.2)

theorem split_block (start n m : ℕ) :
    block start (n+m) = merge (block start n) (block (start+n) m) := by
  have e := List.range'_append (s := start) (m := n) (n := m) (step := 1)
  rw [one_mul] at e
  simp only [block, ← e, List.filter_append, List.length_append, List.map_append,
             flags_append, merge]

end Census

end Langton.Markers
