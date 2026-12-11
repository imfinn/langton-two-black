import Langton.BoardLower

/-!
# Exact exit of the two-arm witness

After the last circuit the left arm is a known eight-column cap followed
by n two-column blocks. Four center moves and one westward sweep bring
the ant to the cap. It then exits in thirteen moves. Thus the earlier
circuit count can be sharpened by 4n + 17 at every width.
-/

namespace Langton

namespace Tile.Arms

def endCap : Word := [2,1,12,27,10,18,10,18]

theorem exitCap : Pass lEnd 7 2 .west 13 endCap 3 (-1) .south := by
  apply sound
  decide +kernel

theorem exitArm (n : ℕ) (z : Word) :
    let v := lEnd ++ rep X' n
    Pass (pair v z) (v.length+1) 2 .west (4*n+17)
      (endCap ++ rep Y' n ++ [2,2] ++ z) 3 (-1) .south := by
  let v := lEnd ++ rep X' n
  have p := (throughWest.padL v).padR z
  have q := ((westward moveX' X'len n).padL lEnd).padR ([2,2] ++ z)
  have r := (exitCap.padR (rep Y' n)).padR ([2,2] ++ z)
  have pq := p.join q (by simp [List.append_assoc, v]) (by simp [v]; omega)
  have m := pq.join r rfl (by norm_num [lEnd])
  exact m.shape rfl rfl (by omega) (by simp [List.append_assoc]) rfl

def duration (n : ℕ) : ℕ := 8*n*n+120*n+313

/-- All pre-read poses are inside, followed by the first outside pose. -/
theorem witness_exit (n : ℕ) :
    (∀ i < duration n, 0 ≤ (run (seed n) i).pos.1 ∧
      (run (seed n) i).pos.1 < 4*(n:ℤ)+18 ∧
      0 ≤ (run (seed n) i).pos.2 ∧ (run (seed n) i).pos.2 < 5) ∧
    (run (seed n) (duration n)).pos = (3,-1) ∧
    (run (seed n) (duration n)).dir = .south := by
  obtain ⟨z, r⟩ := rightList n
  have p := (interleave (leftListExact n 0) r).trans (exitArm n z)
  rw [show 8*(n+4)+(armTime n+8*(n+4)*0)+armTime n+(4*n+17) =
    duration n by unfold armTime duration; ring] at p
  obtain ⟨stay, _, hp, hd⟩ := p.go (seed n) 0 (seed_holds n) (by rw [zero_add]; rfl) rfl
  have len : (pair (L n 0) (startR n)).length = 4*n+18 := witness_length n
  exact ⟨by simpa [Inside, len] using stay, by simpa using hp, hd⟩

theorem duration_eq (n : ℕ) :
    2 * duration n + 130 = (4*n+18)*(4*n+18) + 24*(4*n+18) := by
  unfold duration
  ring

end Tile.Arms

/-- Right padding works since the certified exit is through the bottom.
This gives a uniform lower bound of (N² + 18N − 193)/2. -/
theorem fiveRows_exact_lower (N : ℕ) (hN : 18 ≤ N) : ∃ (c : State) (t : ℕ),
    (∀ z : Point, c.board z = true →
      0 ≤ z.1 ∧ z.1 < (N:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < 5) ∧
    (∀ i < t, 0 ≤ (run c i).pos.1 ∧ (run c i).pos.1 < (N:ℤ) ∧
      0 ≤ (run c i).pos.2 ∧ (run c i).pos.2 < 5) ∧
    (run c t).pos = (3,-1) ∧
    t = 8*((N-18)/4)*((N-18)/4)+120*((N-18)/4)+313 ∧
    N*N + 18*N ≤ 2*t + 193 := by
  let n := (N-18)/4
  have lo : 4*n+18 ≤ N := by unfold n; omega
  have hi : N ≤ 4*n+21 := by unfold n; omega
  obtain ⟨stay, hp, _⟩ := Tile.Arms.witness_exit n
  refine ⟨Tile.Arms.seed n, Tile.Arms.duration n, ?_, ?_, hp, rfl, ?_⟩
  · intro z hz
    have h := Tile.Arms.seed_support n z hz
    omega
  · intro i hi
    have h := stay i hi
    omega
  · calc
      N*N + 18*N ≤ (4*n+21)*(4*n+21)+18*(4*n+21) :=
        Nat.add_le_add (Nat.mul_le_mul hi hi) (Nat.mul_le_mul_left _ hi)
      _ = 2*Tile.Arms.duration n + 193 := by unfold Tile.Arms.duration; ring

end Langton
