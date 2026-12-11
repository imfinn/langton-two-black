import Langton.BoardLowerArms

/-!
# Lower bound for the maximum exit time in five rows

For n ≥ 0 the witness has two arms of 2n + 8 columns each and a central
pair of columns. The head starts on the center pair, pointing west.
After n + 4 full circuits it has made 8n² + 116n + 296 in-board reads.
Padding on the right with up to three empty columns covers every width ≥ 18.
-/

namespace Langton

namespace Tile.Arms

def witness (n : ℕ) : Word := pair (L n 0) (startR n)

theorem witness_length (n : ℕ) : (witness n).length = 4*n + 18 := by
  simp [witness, pair, L, startR, lCap, rCap]
  omega

def seed (n : ℕ) : State where
  pos := ((L n 0).length+1, 2)
  dir := .west
  board p :=
    if 0 ≤ p.1 ∧ p.1 < 4*(n:ℤ)+18 ∧ 0 ≤ p.2 ∧ p.2 < 5 then
      (mask (witness n) p.1.toNat).testBit p.2.toNat
    else false

theorem seed_support (n : ℕ) (p : Point) (h : (seed n).board p = true) :
    0 ≤ p.1 ∧ p.1 < 4*(n:ℤ)+18 ∧ 0 ≤ p.2 ∧ p.2 < 5 := by
  unfold seed at h
  simp only at h
  split at h
  · assumption
  · contradiction

theorem seed_holds (n : ℕ) : Holds (seed n) 0 (witness n) := by
  intro i hi j hj
  rw [witness_length] at hi
  have h : (i:ℤ) < 4*(n:ℤ)+18 := by omega
  have h' : (j:ℤ) < 5 := by omega
  simp [seed, h, h']

theorem witness_delay (n : ℕ) :
    ∀ i < 8*n*n+116*n+296, 0 ≤ (run (seed n) i).pos.1 ∧
      (run (seed n) i).pos.1 < 4*(n:ℤ)+18 ∧
      0 ≤ (run (seed n) i).pos.2 ∧ (run (seed n) i).pos.2 < 5 := by
  obtain ⟨v, l⟩ := leftList n 0
  obtain ⟨z, r⟩ := rightList n
  have step_count :
      8*(n+4)+(armTime n+8*(n+4)*0)+armTime n = 8*n*n + 116*n + 296 := by
    unfold armTime
    ring
  have p := interleave l r
  rw [step_count] at p
  have stay := (p.go (seed n) 0 (seed_holds n) (by rw [zero_add]; rfl) rfl).1
  have len : (pair (L n 0) (startR n)).length = 4*n+18 := witness_length n
  simpa [Inside, len] using stay

end Tile.Arms

/-- The witness gives at least N²/2 + 8N − 93 steps before first exit,
counting the exit move. All initial paint is contained in the rectangle. -/
theorem fiveRows_lower (N : ℕ) (hN : 18 ≤ N) : ∃ (c : State) (t : ℕ),
    (∀ z : Point, c.board z = true →
      0 ≤ z.1 ∧ z.1 < (N:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < 5) ∧
    (∀ i < t, 0 ≤ (run c i).pos.1 ∧ (run c i).pos.1 < (N:ℤ) ∧
      0 ≤ (run c i).pos.2 ∧ (run c i).pos.2 < 5) ∧
    N*N + 16*N ≤ 2*t + 186 := by
  let n := (N-18)/4
  have lo : 4*n+18 ≤ N := by unfold n; omega
  have hi : N ≤ 4*n+21 := by unfold n; omega
  refine ⟨Tile.Arms.seed n, 8*n*n+116*n+296, ?_, ?_, ?_⟩
  · intro z hz
    have h := Tile.Arms.seed_support n z hz
    omega
  · intro i hi
    have h := Tile.Arms.witness_delay n i hi
    omega
  · calc
      N*N + 16*N ≤ (4*n+21)*(4*n+21)+16*(4*n+21) :=
        Nat.add_le_add (Nat.mul_le_mul hi hi) (Nat.mul_le_mul_left _ hi)
      _ ≤ 2*(8*n*n+116*n+296)+186 := by nlinarith

end Langton
