import Langton.SharpVerifier

/-!
# Soundness of the packed product certificate

The data loader only supplies candidate natural numbers. Successor addresses,
word totals and both potential inequalities are checked on the actual
numerals that occur in the theorem. State zero is absorbing, so a rejected
prefix cannot turn into an accepted word.
-/
namespace Langton.BoardUpper.Sharp.Kernel
noncomputable section

private theorem nz {n : ℕ} (h : 0 < n) : Nat.beq n 0 = false := by
  cases e : Nat.beq n 0
  · rfl
  · rw [Nat.beq_eq] at e; omega

private theorem bound (p : Bool) (s : ℕ) (i : Letter) : dest p s i < 65536 := by
  unfold dest
  cases Nat.ble s 65535 <;> cases Nat.beq s 0 <;>
    first | exact Nat.mod_lt _ (by decide : 0 < 65536) | exact (by decide : 0 < 65536)

private theorem zero_read (p : Bool) (w : Word) : machine.read p 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => exact ih

theorem through_eq (p : Bool) (s : ℕ) (w : Word) : through p s w = machine.read p s w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    by_cases h : s = 0
    · subst s; rw [zero_read]; rfl
    · rw [through,nz (Nat.pos_of_ne_zero h),Bool.cond_false,ih]
      rfl

theorem cost_eq (p : Bool) (s : ℕ) (w : Word) : (cost p s w : ℤ) = machine.total p s w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    rw [cost,Nat.add_eq,Nat.cast_add,ih]
    rfl

def holds (r m : ℕ) (y : Option Port) (a b c : ℕ) (X Y : ℤ) : Prop :=
  slot r 0 = m ∧ prev r = y ∧ slot r 2 = a ∧ slot r 3 = b ∧ slot r 4 = c ∧
  X + 8388608 ≤ (slot r 5 : ℤ) ∧ (slot r 6 = 0 ∨ Y + 8388608 ≤ (slot r 6 : ℤ))

instance (r m : ℕ) (y : Option Port) (a b c : ℕ) (X Y : ℤ) :
    Decidable (holds r m y a b c X Y) := by unfold holds; infer_instance

def relation : Product := fun p m y a b c X Y =>
  ∃ i < count p, holds (rows p i) (maskId m) y a b c X Y

private theorem initial (p : Bool) :
    ∀ m < 32, m < count p ∧ holds (rows p m) m none 1 1 1 0 0 := by
  have h : (List.range 32).all (fun m => decide
      (m < count p ∧ holds (rows p m) m none 1 1 1 0 0)) = true := by
    cases p <;> decide +kernel
  simpa only [List.all_eq_true, List.mem_range, decide_eq_true_eq] using h

private theorem getEdge {p r j w} (h : allEdges p r j w) {v} (hv : v ∈ w) :
    ∃ k, edge p r k v := by
  induction w generalizing j with
  | nil => cases hv
  | cons a w ih =>
    rw [allEdges, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hv with e|e
    · exact ⟨_,e.symm ▸ h.1⟩
    · exact ih h.2 e

/-- Every accepted product row satisfies its terminal test and every
possible physical extension stays in the relation. -/
theorem sound (ok : ∀ p i, i < count p → checkRow p i = true) :
    Checked machine relation 4 2 0 450 := by
  constructor
  · intro p
    have hh : terminal p 1 = 0 := by cases p <;> decide +kernel
    refine ⟨⟨by decide,by change 1 < 65536; decide⟩,le_rfl,?_⟩
    change (terminal p 1 : ℤ) ≤ 0
    rw [hh]; exact le_rfl
  · intro p s i hs
    change ¬ (0 < s ∧ s < 65536) at hs
    change dest p s i = 0
    by_cases h : s = 0
    · subst s; rfl
    · have e : Nat.ble s 65535 = false := by
        cases v : Nat.ble s 65535
        · rfl
        · rw [Nat.ble_eq] at v; omega
      rw [dest,e,Bool.cond_false]
  · intro p s _
    change (0:ℤ) - terminal p s ≤ 0
    omega
  · intro p s i _ _
    change (0:ℤ) + 4 ≤ 0 + gain p s i
    rw [gain,Nat.add_eq]; omega
  · intro p m
    exact ⟨_,initial p (maskId m) (maskId_lt m)⟩
  · rintro p m y a b c X Y ⟨i,hi,hmem⟩
    have t := ok p i hi
    rw [checkRow, Bool.and_eq_true] at t
    have e := t.1
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at e
    rcases hmem with ⟨_,_,rfl,_,rfl,hx,hy⟩
    change X + terminal p (slot (rows p i) 2) - terminal (!p) (slot (rows p i) 4) ≤ 2 ∨
      Y + terminal p (slot (rows p i) 2) ≤ 450
    omega
  · rintro p m y a b c X Y x z n u ⟨i,hi,hmem⟩ hs hb hc
    rcases hmem with ⟨hm,rfl,rfl,rfl,rfl,hX,hY⟩
    have t := ok p i hi
    rw [checkRow, Bool.and_eq_true] at t
    have e := t.2
    rw [hm] at e
    obtain ⟨k,hk⟩ := getEdge e (Single_choice hs)
    simp only [edge,through_eq,nz hb.1,nz hc.1,Bool.cond_false,Bool.and_eq_true,
      Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq,Nat.add_eq,and_assoc] at hk
    obtain ⟨ha,hl,hn,hz,ha',hb',hc',hx,hy⟩ := hk
    refine ⟨⟨ha,bound _ _ _⟩,k,hl,hn,hz,ha',hb',hc',?_,?_⟩
    · rw [← cost_eq]
      change X + (gain p (slot (rows p i) 2) (x,z) : ℤ) -
        (cost (!p) (slot (rows p i) 4) u : ℤ) + 8388608 ≤ (slot (rows p k) 5 : ℤ)
      omega
    · change slot (rows p k) 6 = 0 ∨ Y + (gain p (slot (rows p i) 2) (x,z) : ℤ)
        + 8388608 ≤ (slot (rows p k) 6 : ℤ)
      omega

end
end Langton.BoardUpper.Sharp.Kernel
