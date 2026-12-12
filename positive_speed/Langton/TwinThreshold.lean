import Langton.TwinCubic
import Langton.TwinReversal

/-! Even allowing arbitrary regrouping within one level, the sought
quadratic residual estimate would be sharp in order. -/
namespace Langton.Reversal

theorem quadratic_needed (N : ℕ) (hN : 76 ≤ N) :
    ∃ s t, StartsIn N N s ∧ FirstExit N N s t ∧
      ∀ b g, Diagonal.Sign 1 b → Adjacent N b s (t-1) g →
        (N:ℤ)^2 ≤ 16*residual b s (t-1) g := by
  obtain ⟨s,t,hs,ht,lo,_,_⟩ := Twin.cubic_both N hN
  refine ⟨s,t,hs,ht,?_⟩
  intro b g hb hg
  have h := time_bound hb hs ht hg
  have pn : 76 ≤ (N:ℤ) := by omega
  have lo' : ((N:ℤ)-9)^3 ≤ 4*(t:ℤ) := by
    have e := (Nat.cast_le (α:=ℤ)).mpr lo
    rw [Nat.cast_pow,Nat.cast_sub (by omega : 9 ≤ N)] at e
    push_cast at e
    exact e
  have poly : (N:ℤ)^3 + 8*(1+4*(N:ℤ)+(N:ℤ)^2) ≤ 2*((N:ℤ)-9)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr pn) (sq_nonneg (N:ℤ))]
  apply le_of_mul_le_mul_left _ (by omega : 0 < (N:ℤ))
  linarith only [lo',poly,h]

end Langton.Reversal
