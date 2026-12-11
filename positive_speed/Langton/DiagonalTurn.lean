import Langton.Core

/-!
Six arrival directions cannot form three ascending steps and then
three descending steps on a signed diagonal. The middle four displacements
walk around a unit square. The two outer turns would require identical
colours at the shared vertex, which was flipped at the first turn.
-/

namespace Langton.Diagonal

def k (a b : ℤ) (p : Point) : ℤ := a*p.1 + b*p.2

def Sign (a b : ℤ) : Prop := (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)

def up (a b : ℤ) (d : Dir) : Bool := decide (k a b (vec d) = 1)

variable {a b : ℤ}

theorem k_vec (hs : Sign a b) (d : Dir) :
    k a b (vec d) = if up a b d then 1 else -1 := by
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> cases d <;> decide


set_option maxHeartbeats 400000 in
private theorem revisit (hs : Sign a b) :
    ∀ (d : Dir) (u v w x y : Bool),
      let e := turn u d
      let f := turn v e
      let g := turn w f
      let h := turn x g
      up a b d = true →
      up a b e = true →
      up a b f = true →
      up a b g = false →
      up a b h = false →
      up a b (turn y h) = false →
      vec e ≠ 0 ∧ vec e + vec f ≠ 0 ∧ vec e + vec f + vec g ≠ 0 ∧
      vec e + vec f + vec g + vec h = 0 ∧ y = u := by
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;> decide +kernel

theorem no_peak (hs : Sign a b) (s : State)
    (h₀ : up a b s.dir = true)
    (h₁ : up a b (run s 1).dir = true)
    (h₂ : up a b (run s 2).dir = true)
    (h₃ : up a b (run s 3).dir = false)
    (h₄ : up a b (run s 4).dir = false)
    (h₅ : up a b (run s 5).dir = false) : False := by
  obtain ⟨r₁,r₂,r₃,r₄,same⟩ := revisit hs s.dir (read s 0) (read s 1) (read s 2)
    (read s 3) (read s 4) h₀ h₁ h₂ h₃ h₄ h₅
  have h₀' : relPos s 0 = 0 := by simp [relPos, run]
  have h₁' : relPos s 1 ≠ 0 := by
    rw [next_relPos, h₀', zero_add]; exact r₁
  have h₂' : relPos s 2 ≠ 0 := by
    rw [next_relPos, next_relPos, h₀', zero_add]; exact r₂
  have h₃' : relPos s 3 ≠ 0 := by
    rw [next_relPos, next_relPos, next_relPos, h₀', zero_add]; exact r₃
  have h₄' : relPos s 4 = 0 := by
    rw [next_relPos, next_relPos, next_relPos, next_relPos, h₀', zero_add]; exact r₄
  rw [read_eq_relInk, h₄', relInk_succ, if_neg (Ne.symm h₃'),
    relInk_succ, if_neg (Ne.symm h₂'), relInk_succ, if_neg (Ne.symm h₁'),
    relInk_succ, if_pos (Eq.symm h₀'), read_eq_relInk, h₀'] at same
  simp at same

end Langton.Diagonal
