import Langton.Velocity.BlockBudget

open Finset Classical

namespace Langton.Velocity
noncomputable section

/-- One finite-size uniform bound. The starting state and its physical
    ceiling are arbitrary, but the window length B is fixed. -/
def Pilot (c B : Nat) : Prop :=
  ∀ s F, Ceiling s F → ¬ Translating s → c*gain s F B ≤ 2*B

private theorem improve_arithmetic {q R n err Z : Nat}
    (hzero : (q+2)*R+2*Z ≤ 2*n)
    (hgain : R ≤ err+Z)
    (herr : (q+3)*err ≤ n) : (q+3)*R ≤ 2*n := by
  have hh : (q+4)*R ≤ 2*(n+err) := by
    simp only [Nat.add_mul, Nat.mul_add] at *
    omega
  have hm := Nat.mul_le_mul_left (q+3) hh
  have hy : (q+4)*((q+3)*R) ≤ (q+4)*(2*n) := by
    nlinarith only [hm,herr]
  exact Nat.le_of_mul_le_mul_left hy (by omega : 0 < q+4)

/-- If a uniform bound is available at one block length, long enough
    windows improve that bound. All retained blocks are actual portions of
    the trajectory: no deleted segment is spliced into the run. -/
theorem improve_pilot {q B : Nat} (hB : 0 < B) (p : Pilot (q+2) B) :
    ∃ B', 0 < B' ∧ Pilot (q+3) B' := by
  let k := (2*(q+3))*(B+B)
  let C := B+B+k+4*2^k
  let m := 2*(q+3)*C+1
  let n := m*B
  have hm : 0 < m := by dsimp [m]; omega
  have hn : 0 < n := Nat.mul_pos hm hB
  refine ⟨n,hn,?_⟩
  intro s F hc hnt
  let a := #(slow s F n (B+B) k)
  let Z := B * #(flat s F B m)
  have cover := level_cover s F n (B+B) k
  have hshort := short_count (n:=n) (k:=k) hc
  have hgood := good_count (n:=n) (k:=k) hc hnt
  have hdirty := dirty_count (m:=m) (k:=k) hc hB
  have hcover : gain s F n ≤ C+a+Z := by
    unfold C a Z
    rw [Nat.mul_comm B]
    change #(dirty s F n (B+B) k) ≤ #(flat s F B m)*B at hdirty
    omega
  have hcost := weighted_block_budget hc hnt p m
  have hzero : (q+2)*gain s F n+2*Z ≤ 2*n := by
    simpa only [Z,n,Nat.mul_assoc] using hcost
  have hslow : a*k ≤ n*(B+B) := slow_count (n:=n) (k:=k) hc (by omega)
  have hsl : 2*(q+3)*a ≤ n := by
    have a' : (B+B)*(2*(q+3)*a) ≤ (B+B)*n := by
      simpa only [k,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hslow
    exact Nat.le_of_mul_le_mul_left a' (by omega : 0 < B+B)
  have hn' : 2*(q+3)*C ≤ n := by
    have he : m ≤ n := Nat.le_mul_of_pos_right m hB
    dsimp [m] at he
    omega
  have herr : (q+3)*(C+a) ≤ n := by
    rw [Nat.mul_add]
    simp only [Nat.mul_assoc] at hn' hsl
    omega
  exact improve_arithmetic hzero hcover herr

theorem arbitrary_pilot (q : Nat) : ∃ B, 0 < B ∧ Pilot (q+2) B := by
  induction q with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro s F hc _
    have h := gain_le hc 1
    omega
  | succ q ih =>
    obtain ⟨B,hB,h⟩ := ih
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using improve_pilot hB h

theorem frontier_sublinear (k : Nat) : ∃ N, ∀ s F n,
    Ceiling s F → ¬ Translating s → N ≤ n → k*gain s F n ≤ n := by
  obtain ⟨B,hB,hp⟩ := arbitrary_pilot (4*k)
  refine ⟨2*(k*B), ?_⟩
  intro s F n hc hnt hn
  let m := n/B
  let u := n%B
  have huu : u < B := Nat.mod_lt _ hB
  have he : n = m*B+u := by
    simpa [m,u,Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div n B).symm
  have hs := weighted_block_budget hc hnt hp m
  have hmain : 2*(k*gain s F (m*B)) ≤ m*B := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hs
    omega
  have hg := gain_add s F (m*B) u
  have ht := gain_le (roof_valid hc (m*B)) u
  have hu := Nat.mul_le_mul_left k (Nat.le_trans ht (Nat.le_of_lt huu))
  rw [he,hg,Nat.mul_add]
  omega

#print axioms frontier_sublinear

end
end Langton.Velocity
