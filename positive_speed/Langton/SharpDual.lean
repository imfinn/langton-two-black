import Langton.BoardUpperWalk

/-! Reflect the track along its long axis and complement the five paint
bits in each column. The same excursion lemmas then apply on either side. -/

namespace Langton.BoardUpper.Track
variable {N q : ℕ}

private theorem swap_dy (m : Mask) (y : Port) (b : Bool) :
    dy (fun u => !m u) y (!b) = dy m y b := by
  simp only [dy]
  cases b <;> cases m y <;> rfl

private theorem swap_dep (m : Mask) (y z : Port) (b : Bool) :
    dep (fun u => !m u) y z (!b) = !(dep m y z b) := by
  unfold dep
  simp only [swap_dy]
  cases dy m y b <;> cases m z <;> rfl

def dual (r : Track N q) : Track N q where
  x i := (N:ℤ)-1-r.x i
  y := r.y
  fwd i := !r.fwd i
  mask i z u := !r.mask i ((N:ℤ)-1-z) u
  par z := r.par ((N:ℤ)-1-z)
  bound i hi := by have := r.bound i hi; omega
  motion i hi := by
    rw [r.motion i hi]
    cases r.fwd (i+1) <;> simp <;> omega
  sheet i hi hq := by rw [sub_sub_cancel, r.sheet i hi hq]
  flip z := by
    have h := (r.flip ((N:ℤ)-1-(z+1))).symm
    rwa [show (N:ℤ)-1-(z+1)+1 = (N:ℤ)-1-z by omega] at h
  localStep i hi hq := by
    obtain ⟨a,b,c,d⟩ := r.localStep i hi hq
    simp only [sub_sub_cancel, adjacent, swap_dy, swap_dep, b]
    refine ⟨a, trivial, ?_, ?_⟩
    · rw [c]
      funext z
      simp only [toggle]
      split <;> rfl
    · intro z hz
      rw [d _ (by omega)]

theorem dual_par (r : Track N q) (z : ℤ) :
    r.dual.par ((N:ℤ)-z) = !r.par z := by
  change r.par ((N:ℤ)-1-(N-z)) = _
  rw [show (N:ℤ)-1-(N-z) = z-1 by omega]
  have h := r.flip (z-1)
  rw [sub_add_cancel] at h
  cases hp : r.par z <;> cases hs : r.par (z-1) <;> simp_all

end Langton.BoardUpper.Track
