import Langton.B92Chain

/-! # All distinct endpoint dates have the requested margin

These tests refer to zero-based native calendar dates. In either pattern
the times are separated even when comparing different kinds of endpoints.
-/
namespace Langton.F63.B92
open Finset

variable {m d l Q T : ℕ} {c : State} {S : Finset V} {U : Motion} {O : Fin m → V}
  {Vt : Teeth m} {B q u} {i j : ℕ} {I J : V}

private theorem margin {a b : V} (e : Encloses l a b) (long : b.w + l ≤ b.r)
    (p : EndAt a i) (r : EndAt b j) : i+l ≤ j ∨ j+l ≤ i := by
  unfold EndAt at *
  unfold Encloses at e
  omega

theorem Grid.spacing (g : Grid c T m d l S U O Vt B q u)
    (p : I ∈ gridSupport O Vt) (r : J ∈ gridSupport O Vt)
    (a : EndAt I i) (b : EndAt J j) (lt : i < j) : i + l ≤ j := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp p
  obtain ⟨y,_,rfl⟩ := mem_image.mp r
  have long (t : Fin m) : (O t).w + l ≤ (O t).r := by
    have := (g.outer_chain.1 t.rev).2
    simpa using this
  rcases x with t|⟨s,e,t⟩ <;> rcases y with v|⟨z,f,v⟩ <;>
    simp only [Sum.elim_inl,Sum.elim_inr] at a b
  · rcases lt_trichotomy t v with e|rfl|e
    · have := margin (g.chain t v e) (long t) b a
      omega
    · have := long t
      unfold EndAt at a b
      omega
    · have := margin (g.chain v t e) (long v) a b
      omega
  · have := margin (g.contains t z f v) (g.delayed z f v f v) a b
    omega
  · have := margin (g.contains v s e t) (g.delayed s e t e t) b a
    omega
  · have p := g.delayed s e t e t
    have r := g.delayed z f v f v
    unfold EndAt at a b
    rcases lt_trichotomy s z with e₁|rfl|e₁
    · have := g.blocks s z e₁ e t f v
      omega
    · have := g.delayed s e t f v
      have := g.delayed s f v e t
      by_cases eq : (e,t) = (f,v)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        omega
      · have := g.spaced s e t f v eq
        omega
    · have := g.blocks z s e₁ f v e t
      omega

theorem Pattern.spacing (p : Pattern c T m d l Q S)
    (a : Has S i) (b : Has S j) (lt : i < j) : i + l ≤ j := by
  obtain ⟨I,hi,e⟩ := a
  obtain ⟨J,hj,f⟩ := b
  rcases p with p|⟨U,O,Vt,B,q,u,_,g,eq⟩
  · by_cases hl : 0 < l
    · obtain ⟨v,chain⟩ := Pattern.chain (Or.inl p : Pattern c T m d l Q S)
      have all : univ.image v = S := by
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨t,_,rfl⟩ := mem_image.mp hx
          exact (chain.1 t).1
        · rw [card_image_of_injective _ (chain.injective hl),p.1]
          simp
      rw [← all] at hi hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      rcases lt_trichotomy x y with h|rfl|h
      · have := margin (chain.2 x y h).1 (chain.1 y).2 e f
        omega
      · have := (chain.1 x).2
        unfold EndAt at e f
        omega
      · have := margin (chain.2 y x h).1 (chain.1 x).2 f e
        omega
    · omega
  · exact g.spacing (eq ▸ hi) (eq ▸ hj) e f lt

end Langton.F63.B92
