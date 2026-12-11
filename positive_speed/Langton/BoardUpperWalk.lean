import Langton.BoardUpperCert

/-!
Each full excursion to the right pays for its own weight out of the change
of the sum of the potentials on its right. This accounts for nested calls
without assuming that the ant ever leaves a prescribed finite board.
-/

namespace Langton.BoardUpper

/-- A sequence observed just after each horizontal step. The initial
sample may be between pairs. Only the first horizontal step needs this
freedom. -/
structure Track (N q : ℕ) where
  x : ℕ → ℤ
  y : ℕ → Port
  fwd : ℕ → Bool
  mask : ℕ → ℤ → Mask
  par : ℤ → Bool
  bound : ∀ i ≤ q, 0 ≤ x i ∧ x i < (N : ℤ)
  motion : ∀ i < q, x (i+1) = x i + if fwd (i+1) then 1 else -1
  sheet : ∀ i, 0 < i → i ≤ q → par (x i) = oddPort (y i)
  flip : ∀ z, par (z+1) ≠ par z
  localStep : ∀ i, 0 < i → i < q →
    adjacent (mask i (x i)) (y i) (y (i+1)) (fwd i) ∧
    dep (mask i (x i)) (y i) (y (i+1)) (fwd i) = fwd (i+1) ∧
    mask (i+1) (x i) = toggle (mask i (x i)) (y i) (y (i+1)) ∧
    ∀ z, z ≠ x i → mask (i+1) z = mask i z

def tally (x : ℕ → ℤ) (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally x z j + if (x j < z ↔ x (j+1) < z) then 0 else 1

namespace Track
variable {N q : ℕ} (r : Track N q)

def bank (a : ℕ) (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | w+1 => potential (r.par z) (r.mask a z) + bank a (z+1) w

theorem bank_le (a : ℕ) (z : ℤ) (w : ℕ) : r.bank a z w ≤ 6*w := by
  induction w generalizing z with
  | zero => simp [bank]
  | succ w ih =>
    rw [bank]
    have := potential_bound (r.par z) (r.mask a z)
    have := ih (z+1)
    omega

theorem bank_step {a : ℕ} (ha : 0 < a) (haq : a < q) {z : ℤ} (hz : r.x a < z)
    (w : ℕ) : r.bank (a+1) z w = r.bank a z w := by
  induction w generalizing z with
  | zero => rfl
  | succ w ih =>
    rw [bank, bank, (r.localStep a ha haq).2.2.2 z (by omega), ih (by omega)]

theorem mask_same {a b : ℕ} {z : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbq : b ≤ q)
    (hx : ∀ j, a ≤ j → j < b → z ≠ r.x j) : r.mask b z = r.mask a z := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ i h ih =>
    rw [(r.localStep i (by omega) (by omega)).2.2.2 _ (hx i h (by omega))]
    exact ih (by omega) (fun j h₁ h₂ => hx j h₁ (by omega))

/-- First descent through a given seam, when there is one. -/
theorem descend {a b : ℕ} {z : ℤ} (hbq : b ≤ q) (ha : z ≤ r.x a)
    (existsBelow : ∃ i, a ≤ i ∧ i ≤ b ∧ r.x i < z) :
    ∃ m, a < m ∧ m ≤ b ∧ r.x m = z-1 ∧ r.fwd m = false ∧
      ∀ j, a ≤ j → j < m → z ≤ r.x j := by
  let m := Nat.find existsBelow
  obtain ⟨hma, hmb, hmx⟩ : a ≤ m ∧ m ≤ b ∧ r.x m < z := Nat.find_spec existsBelow
  have ham : a < m := lt_of_le_of_ne hma (by intro h; rw [h] at ha; omega)
  have H : ∀ j, a ≤ j → j < m → z ≤ r.x j := by
    intro j hj hjm
    exact le_of_not_gt (fun h => Nat.find_min existsBelow hjm ⟨hj, by omega, h⟩)
  have hx := H (m-1) (by omega) (by omega)
  have hs := r.motion (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hs
  refine ⟨m, ham, hmb, ?_, ?_, H⟩
  · split at hs <;> omega
  · split at hs <;> simp_all only [Bool.not_eq_true]; omega

/-- A finite excursion starting in column z and ending just to its left.
The continuation price covers the case of a column reentered from its
right child. The initial column's own credit is incorporated into price
only on a rightward entry. -/
theorem excursion (a b : ℕ) (z : ℤ) (w : ℕ) (ha : 0 < a) (hab : a < b)
    (hbq : b ≤ q) (hz : z + (w : ℤ) + 1 = (N : ℤ))
    (hxa : r.x a = z) (hxb : r.x b = z-1)
    (hin : ∀ j, a ≤ j → j < b → z ≤ r.x j) :
    price (r.mask a z) (r.y a) (r.fwd a) (r.y b) + r.bank a (z+1) w ≤ r.bank b z (w+1) := by
  generalize he : b-a = n
  induction n using Nat.strong_induction_on generalizing a b w z with
  | h n ih =>
    have hloc := r.localStep a ha (by omega)
    rw [hxa] at hloc
    obtain ⟨hstep, hdep, hmask, _⟩ := hloc
    have hmove := r.motion a (by omega)
    rw [hxa] at hmove
    have hsheet := r.sheet a ha (by omega)
    rw [hxa] at hsheet
    have unchanged : r.bank (a+1) (z+1) w = r.bank a (z+1) w :=
      r.bank_step ha (by omega) (by omega) w
    cases hf : r.fwd (a+1) with
    | false =>
      rw [hf] at hdep hmove
      simp only [Bool.false_eq_true, ↓reduceIte] at hmove
      have eq : b = a+1 := by
        by_contra h
        have := hin (a+1) (by omega) (by omega)
        omega
      subst b
      rw [bank, unchanged, hsheet, hmask]
      exact Nat.add_le_add_right (ret _ _ _ _ hstep hdep) _
    | true =>
      rw [hf] at hdep hmove
      simp only [↓reduceIte] at hmove
      obtain ⟨m, ham, hmb, hxm, hfm, hbefore⟩ :=
        r.descend (a := a+1) (z := z+1) hbq (by omega) ⟨b, by omega, le_rfl, by omega⟩
      rw [add_sub_cancel_right] at hxm
      have hm : m < b := lt_of_le_of_ne hmb (by rintro rfl; omega)
      have same : r.mask m z = r.mask (a+1) z :=
        r.mask_same (by omega) (by omega) (by omega) (fun j h₁ h₂ => by
          have := hbefore j h₁ h₂
          omega)
      have hpm := r.sheet m (by omega) (by omega)
      rw [hxm] at hpm
      have hpy : oddPort (r.y m) = oddPort (r.y a) := hpm.symm.trans hsheet
      have hpz : oddPort (r.y (a+1)) ≠ oddPort (r.y m) := by
        rw [← r.sheet (a+1) (by omega) (by omega), hmove, ← hpm]
        exact r.flip z
      have hprice := advance _ _ _ _ hstep hdep (r.y m) (r.y b) hpy
      have h₂ := ih (b-m) (by omega) m b z w (by omega) hm hbq hz hxm hxb
        (fun j hj hj' => hin j (by omega) hj') rfl
      rw [hfm, same, hmask] at h₂
      simp only [price, Bool.false_eq_true, ↓reduceIte] at h₂
      have h₁ : weight (r.y (a+1)) (r.y m) + r.bank (a+1) (z+1) w ≤ r.bank m (z+1) w := by
        cases w with
        | zero =>
          have := (r.bound (a+1) (by omega)).2
          omega
        | succ w =>
          have h₁ := ih (m-(a+1)) (by omega) (a+1) m (z+1) w (by omega) ham (by omega)
            (by omega) hmove (by omega) hbefore rfl
          have sheet := r.sheet (a+1) (by omega) (by omega)
          rw [hmove] at sheet
          rw [hf] at h₁
          simp only [price, if_true, hpz, if_false] at h₁
          rw [bank, sheet]
          omega
      omega


/-- On a stretch above the seam only its final step can cross back. -/
theorem above {a b : ℕ} {z : ℤ} (hab : a ≤ b) (hx : z ≤ r.x a)
    (hs : ∀ j, a ≤ j → j < b → z ≤ r.x j) :
    tally r.x z b = tally r.x z a + if r.x b < z then 1 else 0 := by
  induction b, hab using Nat.le_induction with
  | base => simp [not_lt_of_ge hx]
  | succ i h ih =>
    have hi := hs i h (by omega)
    specialize ih (fun j h₁ h₂ => hs j h₁ (by omega))
    by_cases ht : r.x (i+1) < z <;> simp [tally, ih, not_lt_of_ge hi, ht]

/-- An initial sample to the left cannot have an incomplete departure
at that end. Each completed excursion consumes at least one unit. -/
theorem from_left {z : ℤ} {w : ℕ} (hz : z + (w : ℤ) + 1 = (N : ℤ))
    (a : ℕ) (ha : a ≤ q) (hxa : r.x a < z) :
    tally r.x z q + 2 * r.bank (max a 1) z (w+1)
      ≤ tally r.x z a + 12 * (w+1) + 1 := by
  generalize he : q-a = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have cap := r.bank_le (max a 1) z (w+1)
    rcases ha.eq_or_lt with h|h
    · rw [h] at cap ⊢
      omega
    have bank_a : r.bank (max a 1) z (w+1) = r.bank (a+1) z (w+1) := by
      cases a with
      | zero => rfl
      | succ a =>
        rw [max_eq_left (by omega : 1 ≤ a+1)]
        exact (r.bank_step (by omega) h hxa _).symm
    rw [bank_a]
    by_cases hfirst : r.x (a+1) < z
    · have h₁ := ih (q-(a+1)) (by omega) (a+1) h hfirst rfl
      rw [max_eq_left (by omega : 1 ≤ a+1)] at h₁
      simpa only [tally, hxa, hfirst, iff_self, ↓reduceIte, Nat.add_zero] using h₁
    have h₁ : tally r.x z (a+1) = tally r.x z a + 1 := by simp [tally, hxa, hfirst]
    have hmove := r.motion a h
    have hx : r.x (a+1) = z := by split at hmove <;> omega
    have fwd : r.fwd (a+1) = true := by split at hmove; assumption; omega
    by_cases ret : ∃ i, a+1 ≤ i ∧ i ≤ q ∧ r.x i < z
    · obtain ⟨b, hab, hb, hxb, _, hbefore⟩ := r.descend (le_refl q) hx.ge ret
      have hexc := r.excursion (a+1) b z w (by omega) hab hb hz hx hxb hbefore
      have pa := r.sheet (a+1) (by omega) (by omega)
      have pb := r.sheet b (by omega) hb
      rw [hx] at pa
      rw [hxb] at pb
      have ne : oddPort (r.y (a+1)) ≠ oddPort (r.y b) := by
        rw [← pa, ← pb]
        simpa only [sub_add_cancel] using r.flip (z-1)
      rw [fwd] at hexc
      simp only [price, if_true, ne, if_false] at hexc
      have ht := r.above hab.le hx.ge hbefore
      rw [if_pos (by omega : r.x b < z)] at ht
      have h₂ := ih (q-b) (by omega) b hb (by omega) rfl
      rw [max_eq_left (by omega : 1 ≤ b)] at h₂
      have := weight_pos (r.y (a+1)) (r.y b)
      rw [bank, pa]
      omega
    · have ht := r.above (a := a+1) (z := z) (b := q) h hx.ge (fun j h₁ h₂ =>
        le_of_not_gt fun h₃ => ret ⟨j, h₁, h₂.le, h₃⟩)
      rw [bank_a] at cap
      split at ht
      · exact False.elim (ret ⟨q, h, le_rfl, by assumption⟩)
      · omega

theorem seam (z : ℤ) (w : ℕ) (hz : z + (w : ℤ) + 1 = (N : ℤ)) :
    tally r.x z q ≤ 12*(w+1)+2 := by
  by_cases h : r.x 0 < z
  · have ht := r.from_left hz 0 (Nat.zero_le _) h
    rw [tally] at ht
    omega
  by_cases ret : ∃ i, 0 ≤ i ∧ i ≤ q ∧ r.x i < z
  · obtain ⟨b, hab, hb, hxb, _, hbefore⟩ :=
      r.descend (le_refl q) (le_of_not_gt h) ret
    have ht := r.above hab.le (le_of_not_gt h) hbefore
    rw [tally] at ht
    have := r.from_left hz b hb (by omega)
    split at ht <;> omega
  · have ht := r.above (a := 0) (b := q) (Nat.zero_le _) (le_of_not_gt h)
      (fun j h₁ h₂ => le_of_not_gt fun h₃ => ret ⟨j, h₁, h₂.le, h₃⟩)
    rw [tally] at ht
    split at ht <;> omega

end Track
end Langton.BoardUpper
