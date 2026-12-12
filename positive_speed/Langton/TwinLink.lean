import Langton.TwinRoute

/-! # A downward connector between two seven-row tiles

The first 4(n+2) moves zigzag east in the two vacant rows below the
upper tile. The last nine moves turn back toward the next tile, using
only the extra three columns on the right. -/
namespace Langton.Twin
open Stack

private theorem small {A : Point → Bool} {p q : Point} {d e : Dir} {t : ℕ}
    (L : List Point)
    (good : check A (fun _ _ => true) (fun _ => true) q e t 0 L p d) :
    Route (fun z => A z) p d q e t 0 := by
  refine ⟨color L, fun s hp hd hb => ?_⟩
  obtain ⟨a,b,c,_⟩ := checked good s hp hd hb
  exact ⟨fun i hi => (a i hi).1,b,c,Nat.zero_le _⟩

private def cell (z : Point) := decide (0 ≤ z.1+z.2 ∧ z.1+z.2 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 0)
private def corner (z : Point) := decide (0 ≤ z.1 ∧ z.1 ≤ 2 ∧ -4 ≤ z.2 ∧ z.2 ≤ 0 ∧ (z.1 ≠ 0 ∨ z.2 ≠ -1))

private theorem first :
    Route (fun z => cell z) (0,0) .south (2,0) .north 4 0 :=
  small [(0,0),(1,-1),(2,-1)] (by decide +kernel)

private theorem later :
    Route (fun z => cell z) (0,0) .north (2,0) .north 4 0 :=
  small [(1,-1),(2,-1)] (by decide +kernel)

private theorem finish :
    Route (fun z => corner z) (0,0) .north (-1,-4) .west 9 0 :=
  small [(1,-1),(1,-2),(0,-3)] (by decide +kernel)

private def band (a w : ℤ) (z : Point) : Prop :=
  a ≤ z.1+z.2 ∧ z.1+z.2 < a+w ∧ -1 ≤ z.2 ∧ z.2 ≤ 0

private theorem zigzag (a : ℤ) (k : ℕ) :
    Route (band a (2*((k:ℤ)+1))) (a,0) .south
      (a+2*((k:ℤ)+1),0) .north (4*(k+1)) 0 := by
  induction k with
  | zero =>
    have h := first.move (a,0)
    simp only [Prod.mk_add_mk,zero_add,show (2:ℤ)+a=a+2 by omega] at h
    norm_num
    exact h.grow (by intro z hz; simp [cell,band] at hz ⊢; omega)
  | succ k ih =>
    let p : ℤ := a+2*((k:ℤ)+1)
    have h := later.move (p,0)
    simp only [Prod.mk_add_mk,zero_add] at h
    have hh := ih.join h (by
      intro z h₁ h₂
      unfold band at h₁
      simp [cell,p] at h₂
      omega)
    have eq : (2:ℤ) + p = a+2*(((k+1:ℕ):ℤ)+1) := by unfold p; omega
    rw [eq,show 4*(k+1)+4=4*(k+1+1) by omega,add_zero] at hh
    exact hh.grow (by
      intro z hz
      simp [band,cell,p] at hz ⊢
      omega)

/-- Coordinates relative to the bottom of the departing tile. -/
def linkZone (n : ℕ) (z : Point) :=
  Rect (2*n+4) (-2) (2*n+4) 2 z ∨ Rect (4*n+8) (-5) 3 5 z

theorem link (n : ℕ) :
    Route (linkZone n) (2*n+4,-1) .south (4*n+7,-5) .west (4*n+17) 0 := by
  have a := (zigzag (2*n+4) (n+1)).move (0,-1)
  have b := finish.move (4*n+8,-1)
  have eq : (2*(n:ℤ)+4)+2*(((n+1:ℕ):ℤ)+1) = 4*n+8 := by omega
  simp only [Prod.mk_add_mk,zero_add,add_zero,eq] at a b
  have c := a.join b (by
    intro z h₁ h₂; simp [band] at h₁; simp [corner] at h₂; omega)
  rw [show (-1:ℤ)+(4*n+8) = 4*n+7 by omega,show (-4:ℤ)+ -1 = -5 by decide,
    show 4*(n+1+1)+9=4*n+17 by omega,add_zero] at c
  apply c.grow
  intro z hz
  simp [linkZone,Rect,band,corner] at hz ⊢
  omega

end Langton.Twin
