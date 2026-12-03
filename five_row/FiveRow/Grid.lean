import FiveRow.Global

namespace FiveRow

def rectRegion (n : ℕ) : Finset ℤ := (Finset.range n).image (fun k : ℕ => (k : ℤ))

@[simp] theorem mem_rectRegion {x : ℤ} {n : ℕ} : x ∈ rectRegion n ↔ 0 ≤ x ∧ x < n := by
  simp only [rectRegion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x.toNat, by omega, by omega⟩

def colMask (masks : List ℕ) (i : ℤ) :=
  if i < 0 then 0 else masks[i.toNat]?.getD 0

end FiveRow
