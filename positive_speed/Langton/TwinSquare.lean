import Langton.TwinLink

/-! # Stacking seven-row tiles to force cubically many equal reads
A pair of layers never shares a read cell. The unbounded dynamics is
used throughout, including the last step through the bottom edge.
-/
namespace Langton.Twin
open Stack PairChronology

def tile (n t m : ℕ) : Prop :=
  Route (Rect 0 0 (4*(n:ℤ)+8) 7) (4*(n:ℤ)+7,5) .west
    (2*(n:ℤ)+4,-1) .south t m

/-- The footprint of k+1 layers. The occupied part of the right margin
runs from row 5 through row 10k+4. -/
def region (n k : ℕ) (z : Point) : Prop :=
  Rect 0 0 (4*(n:ℤ)+8) (10*k+7) z ∨ Rect (4*(n:ℤ)+8) 5 3 (10*k) z

theorem tower {n t m : ℕ} (h : tile n t m) (k : ℕ) :
    Route (region n k) (4*(n:ℤ)+7,10*k+5) .west (2*(n:ℤ)+4,-1) .south
      ((k+1)*t+k*(4*n+17)) ((k+1)*m) := by
  unfold tile at h
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,zero_add,one_mul]
    exact h.grow (by intro z hz; left; simpa [Rect] using hz)
  | succ k ih =>
    have top := h.join (link n) (by
      intro z a b
      simp only [Rect] at a
      simp only [linkZone,Rect] at b
      omega)
    have pair := top.move (0,10*((k:ℤ)+1))
    have start : (5:ℤ)+10*(k+1) = 10*((k+1:ℕ):ℤ)+5 := by omega
    have stop : (-5:ℤ)+10*(k+1) = 10*k+5 := by omega
    simp only [Prod.mk_add_mk,add_zero,start,stop] at pair
    have all := pair.join ih (by
      intro z a b
      simp only [Prod.fst_sub,Prod.snd_sub,linkZone,Rect] at a
      simp only [region,Rect] at b
      omega)
    rw [show t+(4*n+17)+((k+1)*t+k*(4*n+17)) =
        (k+1+1)*t+(k+1)*(4*n+17) by ring,
      show m+(k+1)*m=(k+1+1)*m by ring] at all
    apply all.grow
    intro z hz
    simp only [Prod.fst_sub,Prod.snd_sub,linkZone,region,Rect] at hz ⊢
    omega

/-- The last layer lands just below the square. Increasing the side
length preserves this exit, so one construction works on a whole range
of square sizes. -/
theorem square_large {n N K m t : ℕ} (hK : 1 ≤ K)
    (hx : 4*n+11 ≤ N) (hy : 10*K ≤ N)
    (ht : Route (Rect 0 0 (4*(n:ℤ)+8) 7) (4*(n:ℤ)+7,5) .west
      (2*(n:ℤ)+4,-1) .south t m) :
    ∃ s, StartsIn N N s ∧ FirstExit N N s (K*t+(K-1)*(4*n+17)) ∧
      K*m ≤ hits s (K*t+(K-1)*(4*n+17)-2) := by
  classical
  have lay := tower (n:=n) (t:=t) (m:=m) ht (K-1)
  rw [Nat.sub_add_cancel hK] at lay
  obtain ⟨paint,hr⟩ := lay
  let s : State := ⟨fun z => if region n (K-1) z then paint z else false,
    (4*(n:ℤ)+7,10*((K-1:ℕ):ℤ)+5),.west⟩
  have sub {z} (h : region n (K-1) z) : InBoard N N z := by
    simp only [region,Rect] at h
    unfold InBoard
    omega
  obtain ⟨stay,ending,_,high⟩ := hr s rfl rfl (fun _ h => if_pos h)
  refine ⟨s,⟨?_,?_⟩,firstExit_of_prefix (fun i hi => sub (stay i hi)) ?_,high⟩
  · simp only [s,InBoard]
    omega
  · intro z hz
    apply sub
    by_contra he
    simp [s,he] at hz
  · rw [ending]; simp [InBoard]

end Langton.Twin
