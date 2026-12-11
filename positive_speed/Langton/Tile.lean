import Langton.TilePassage

/-! # A quadratic delay tile on the ordinary infinite grid -/

namespace Langton

/-- The five rows occupy y = 0,…,4. The values of this function elsewhere
are ignored by the passage theorem. -/
def tileBoard (n : ℕ) (p : Point) : Bool :=
  (Tile.mask (Tile.initial n) p.1.toNat).testBit p.2.toNat

/-- Enter the tile on row three from the east. Exit to the west after
exactly 8n²+52n+64 moves. The last departure is on white. -/
theorem tile_pass (n : ℕ) (hn : 1 ≤ n) (c : State)
    (hp : c.pos = (4*(n:ℤ)+5,3)) (hd : c.dir = .west)
    (hb : ∀ p : Point, 0 ≤ p.1 → p.1 < 4*(n:ℤ)+6 → 0 ≤ p.2 → p.2 < 5 →
        c.board p = tileBoard n p) :
    (∀ i < 8*n*n+52*n+64, 0 ≤ (run c i).pos.1 ∧ (run c i).pos.1 < 4*(n:ℤ)+6 ∧
      0 ≤ (run c i).pos.2 ∧ (run c i).pos.2 < 5) ∧
    (run c (8*n*n+52*n+64)).pos = (-1,3) ∧ (run c (8*n*n+52*n+64)).dir = .west ∧
    read c (8*n*n+52*n+64-1) = false := by
  have start : Tile.Holds c 0 (Tile.initial n) := by
    intro i hi j hj
    rw [Tile.initial_len] at hi
    simpa [tileBoard] using hb (i,j) (by simp) (by simp; omega) (by simp)
      (by simp; omega)
  obtain ⟨stay, hv, he, hg⟩ := (Tile.passage n hn).go c 0 start (by simpa) hd
  rw [zero_add] at he
  refine ⟨?_, he, hg, Tile.last_white n (by omega) hv he hg⟩
  intro i hi
  simpa [Tile.Inside] using stay i hi

end Langton
