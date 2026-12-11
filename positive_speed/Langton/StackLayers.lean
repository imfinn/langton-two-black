import Langton.StackReplay
import Langton.Tile

/-! Alternate unchanged tiles with half-turned copies. The two short
connectors are offset in height so that each stage reads only fresh cells. -/
namespace Langton.Stack

def width (n : ℕ) : ℤ := 4*(n:ℤ)+6
def cost (n : ℕ) : ℕ := 8*n*n + 52*n + 64

theorem base (n : ℕ) (hn : 1 ≤ n) :
    Route (Rect 0 0 (width n) 5) (width n-1,3) .west (-1,3) .west (cost n) false := by
  refine ⟨tileBoard n, fun c hp hd hb => ?_⟩
  have he : width n - 1 = 4*(n:ℤ)+5 := by unfold width; omega
  rw [he] at hp
  simpa only [Rect,zero_add,width,cost] using
    tile_pass n hn c hp hd (fun z hx hx' hy hy' => hb z
      (by simpa [Rect,width] using And.intro hx ⟨hx',hy,hy'⟩))

theorem down (n : ℕ) (hn : 1 ≤ n) (y : ℤ) :
    Route (Rect 0 y (width n) 5) (width n-1,y+3) .west (-1,y+3) .west (cost n) false := by
  have h := (base n hn).move (0,y)
  simp only [Prod.mk_add_mk,add_zero,show (3:ℤ)+y = y+3 by omega] at h
  exact h.grow (by intro z hz; simp [Rect] at *; omega)

theorem up (n : ℕ) (hn : 1 ≤ n) (y : ℤ) :
    Route (Rect 0 (y+5) (width n) 5) (0,y+6) .east
      (width n,y+6) .east (cost n) false := by
  have h := (base n hn).rotate (width n-1,y+9)
  simp only [Prod.mk_sub_mk,opposite,sub_self,show y+9-3 = y+6 by omega,
    show width n-1-(-1) = width n by omega] at h
  exact h.grow (by intro z hz; simp [Rect] at *; omega)

theorem turnLeft (y : ℤ) :
    Route (Rect (-2) (y+3) 2 4) (-1,y+3) .west (0,y+6) .east 6 false := by
  have h := westPath.move (-1,y+3)
  simp only [Prod.mk_add_mk,zero_add,show (1:ℤ)+ -1 = 0 by decide,
    show 3+(y+3) = y+6 by omega] at h
  exact h.grow (by intro z hz; simp [Rect,westLink] at hz ⊢; omega)

theorem turnRight (w y : ℤ) :
    Route (Rect w (y+6) 2 8) (w,y+6) .east (w-1,(y+10)+3) .west 14 true := by
  have h := eastPath.move (w,y+6)
  simp only [Prod.mk_add_mk,zero_add,show (-1:ℤ)+w = w-1 by omega,
    show 7+(y+6) = y+10+3 by omega] at h
  exact h.grow (by intro z hz; simp [Rect,eastLink] at hz ⊢; omega)

def zone (w y h extra : ℤ) (p : Point) :=
  Rect 0 y w (h+extra) p ∨ Rect (-2) (y+3) 2 h p ∨ Rect w (y+6) 2 h p

theorem pair (n : ℕ) (hn : 1 ≤ n) (y : ℤ) :
    Route (zone (width n) y 10 0) (width n-1,y+3) .west
      (width n-1,(y+10)+3) .west (2*cost n+20) true := by
  have hw : 0 ≤ width n := by unfold width; omega
  have h₁ := (down n hn y).join (turnLeft y) (by decide)
    (by intro z a b; unfold Rect at a b; omega)
  have h₂ := (up n hn y).join (turnRight (width n) y) (by decide)
    (by intro z a b; unfold Rect at a b; omega)
  have h := h₁.join h₂ (by omega) (by
    intro z a b; simp only [Rect] at a b; omega)
  rw [show cost n + 6 + (cost n + 14) = 2*cost n+20 by omega] at h
  exact h.grow (by intro z hz; simp only [zone,Rect] at hz ⊢; omega)

/-- k full pairs followed by one unrotated tile. -/
def clock (n k : ℕ) := k * (2*cost n+20) + cost n

theorem layers (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (y : ℤ) :
    Route (zone (width n) y (10*k) 5) (width n-1,y+3) .west
      (-1,y+10*k+3) .west (clock n k) false := by
  have hw : 0 ≤ width n := by unfold width; omega
  induction k generalizing y with
  | zero =>
    simp only [clock, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add]
    exact (down n hn y).grow fun z hz => Or.inl hz
  | succ k ih =>
    have pos : 0 < clock n k := by unfold clock cost; omega
    have h := (pair n hn y).join (ih (y+10)) pos (by
      intro z a b
      simp only [zone,Rect] at a b
      omega)
    rw [show clock n (k+1) = (2*cost n+20) + clock n k by unfold clock; ring,
      show y+10*((k+1 : ℕ):ℤ)+3 = y+10+10*k+3 by push_cast; ring]
    exact h.grow (by intro z hz; simp only [zone,Rect] at hz ⊢; omega)

end Langton.Stack
