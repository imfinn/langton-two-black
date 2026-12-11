import Langton.Velocity.Frontier
import Mathlib.Order.Interval.Finset.Nat

open Finset BigOperators Classical

namespace Langton.Velocity
noncomputable section

def Levels (R : Nat) : Finset Nat := Ioc 0 R
def high (R b : Nat) : Finset Nat := Ioc (R-b) R
def short (s : State) (F : Int) (n k : Nat) : Finset Nat :=
  (Levels (gain s F n)).filter fun j => n < hit s F j+k
def good (s : State) (F : Int) (n k : Nat) : Finset Nat :=
  (Levels (gain s F n)).filter (Clean s F n k)
def slow (s : State) (F : Int) (n b k : Nat) : Finset Nat :=
  (Levels (gain s F n)).filter fun j =>
    j+b ≤ gain s F n ∧ hit s F j+k ≤ n ∧ hit s F j+k < hit s F (j+b)
def dirty (s : State) (F : Int) (n b k : Nat) : Finset Nat :=
  (Levels (gain s F n)).filter fun j =>
    j+b ≤ gain s F n ∧ hit s F j+k ≤ n ∧ hit s F (j+b) ≤ hit s F j+k ∧
      ¬ Clean s F n k j

theorem level_cover (s : State) (F : Int) (n b k : Nat) :
    gain s F n ≤ b + #(short s F n k) + #(good s F n k) +
      #(slow s F n b k) + #(dirty s F n b k) := by
  let R := gain s F n
  have cover : Levels R ⊆ high R b ∪ short s F n k ∪ good s F n k ∪
      slow s F n b k ∪ dirty s F n b k := by
    intro j hj
    have hj' := mem_Ioc.mp hj
    by_cases h₁ : j+b ≤ R
    · by_cases h₂ : hit s F j+k ≤ n
      · by_cases h₃ : hit s F (j+b) ≤ hit s F j+k
        · by_cases h₄ : Clean s F n k j
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,h₄⟩)))
          · exact mem_union_right _ (mem_filter.mpr ⟨hj,h₁,h₂,h₃,h₄⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,h₁,h₂,by omega⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨hj,by omega⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_Ioc.mpr ⟨by omega,hj'.2⟩))))
  have h₁ := card_le_card cover
  have h₂ := card_union_le (high R b) (short s F n k)
  have h₃ := card_union_le (high R b ∪ short s F n k) (good s F n k)
  have h₄ := card_union_le (high R b ∪ short s F n k ∪ good s F n k) (slow s F n b k)
  have h₅ := card_union_le
    (high R b ∪ short s F n k ∪ good s F n k ∪ slow s F n b k) (dirty s F n b k)
  have htop : #(high R b) ≤ b := by simp [high]; omega
  have htotal : #(Levels R) = R := by simp [Levels]
  change R ≤ _
  omega

theorem short_count {s F n k} (hc : Ceiling s F) : #(short s F n k) ≤ k := by
  have hh := card_le_card_of_injOn (hit s F) (s:=short s F n k) (t:=Ioc (n-k) n)
    (fun j hj => by
      obtain ⟨hj,hshort⟩ := mem_filter.mp hj
      obtain ⟨hjp,hjR⟩ := mem_Ioc.mp hj
      have hu := hit_le hjR
      have he := (first_exact hc hjp (hit_first hjR)).1
      have hpos : 0 < hit s F j := by
        by_contra! hh
        have hzero : hit s F j = 0 := by omega
        rw [hzero,gain_zero] at he
        omega
      exact mem_Ioc.mpr ⟨by omega,hu⟩)
    (fun j hj l hl h => by
      obtain ⟨hj,_⟩ := mem_filter.mp hj
      obtain ⟨hl,_⟩ := mem_filter.mp hl
      obtain ⟨hp,hjR⟩ := mem_Ioc.mp hj
      obtain ⟨hq,hlR⟩ := mem_Ioc.mp hl
      have a := (first_exact hc hp (hit_first hjR)).1
      have b := (first_exact hc hq (hit_first hlR)).1
      rw [show hit s F j = hit s F l from h] at a
      omega)
  exact hh.trans (by simp; omega)

theorem good_count {s F n k} (hc : Ceiling s F) (hnt : ¬ Translating s) :
    #(good s F n k) ≤ 4*2^k := by
  apply clean_key_bound hc hnt
  intro j hj
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  exact ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2,ha⟩

theorem mod_gap {a c b : Nat} (h : a < c) (e : a%b = c%b) : a+b ≤ c := by
  have e₁ := Nat.mod_add_div a b
  have e₂ := Nat.mod_add_div c b
  have hdiv : a/b < c/b := by
    by_contra! hneg
    have hm := Nat.mul_le_mul_left b hneg
    omega
  have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hdiv)
  rw [Nat.mul_succ] at hh
  omega

theorem slow_count {s F n b k} (hc : Ceiling s F) (hb : 0 < b) :
    #(slow s F n b k) * k ≤ n*b := by
  let f : Nat × Nat → Nat × Nat := fun q => (hit s F q.1+q.2,q.1%b)
  let A := (slow s F n b k) ×ˢ (range k)
  let B := range n ×ˢ range b
  have hits : ∀ z ∈ A, f z ∈ B := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have ht := (mem_filter.mp hx).2.2.1
    have hy' := mem_range.mp hy
    exact mem_product.mpr ⟨mem_range.mpr (by change hit s F z.1+z.2 < n; omega),
      mem_range.mpr (Nat.mod_lt _ hb)⟩
  have ordered : ∀ z w, z ∈ A → w ∈ A → z.1 < w.1 → f z ≠ f w := by
    intro z w hz hw ho he
    have e₁ : hit s F z.1+z.2 = hit s F w.1+w.2 := congrArg Prod.fst he
    have e₂ : z.1%b = w.1%b := congrArg Prod.snd he
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    obtain ⟨hw₁,_⟩ := mem_product.mp hw
    have hv := (mem_Ioc.mp ((mem_filter.mp hw₁).1)).2
    have hh := (mem_filter.mp hz₁).2
    have gap := mod_gap ho e₂
    have ht : hit s F (z.1+b) ≤ hit s F w.1 := by
      by_cases he : z.1+b = w.1
      · simp [he]
      · exact Nat.le_of_lt (hit_lt_hit hc (by omega) hv (by omega))
    have hu := mem_range.mp hz₂
    omega
  have hinj : (↑A : Set (Nat × Nat)).InjOn f := by
    intro z hz w hw he
    have hz' : z ∈ A := hz
    have hw' : w ∈ A := hw
    have hfst : z.1 = w.1 := by
      apply Classical.byContradiction
      intro hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · exact ordered z w hz' hw' hl he
      · exact ordered w z hw' hz' hl he.symm
    have e₁ : hit s F z.1+z.2 = hit s F w.1+w.2 := congrArg Prod.fst he
    rw [hfst] at e₁
    exact Prod.ext hfst (by omega)
  have hh := card_le_card_of_injOn f hits hinj
  simpa [A,B] using hh

end
end Langton.Velocity
