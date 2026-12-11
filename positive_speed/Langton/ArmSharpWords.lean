import Langton.SharpCore
import Langton.SharpDual

/-!
A crossing list contains every crossed port in order, with no distinction
between a rightward crossing and a leftward one. A segment whose endpoints
are both to the left of the seam consists of complete rightward excursions.
-/

namespace Langton.BoardUpper.Sharp

structure Rule (P : Bool → ℕ → Word → Prop) : Prop where
  nil : ∀ p n, P p n []
  cons : ∀ {p n k m m' x z w v},
    Feed p m ((x,z) :: w) m' v → P (!p) n v →
    P (!p) k (shift ((x,z) :: w)) → P p (n+1) ((x,z) :: w)

def ports : Word → List Port
  | [] => []
  | (x,z) :: w => x :: z :: ports w

@[simp] theorem ports_length (w : Word) : (ports w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ports, ih]; omega

@[simp] theorem ports_append (v w : Word) : ports (v ++ w) = ports v ++ ports w := by
  induction v with
  | nil => rfl
  | cons l v ih => simp [ports, ih]

theorem ports_shift (x z : Port) (w : Word) :
    ∃ y, ports ((x,z) :: w) = x :: (ports (shift ((x,z) :: w)) ++ [y]) := by
  induction w generalizing x z with
  | nil => exact ⟨z, rfl⟩
  | cons l w ih =>
    obtain ⟨u,v⟩ := l
    obtain ⟨y,hy⟩ := ih u v
    refine ⟨y,?_⟩
    change x :: z :: ports ((u,v) :: w) = _
    rw [hy]
    rfl

variable {N q : ℕ} (r : Track N q)

def scan (z : ℤ) : ℕ → List Port
  | 0 => []
  | i+1 => if (r.x i < z ↔ r.x (i+1) < z) then scan z i else scan z i ++ [r.y (i+1)]

theorem scan_length (z : ℤ) (a : ℕ) : (scan r z a).length = tally r.x z a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [scan,tally]
    split <;> simp [ih]

theorem scan_dual (z : ℤ) (a : ℕ) : scan r.dual (N-z) a = scan r z a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [scan,scan,ih]
    have h : (r.dual.x a < (N:ℤ)-z ↔ r.dual.x (a+1) < (N:ℤ)-z) ↔
        (r.x a < z ↔ r.x (a+1) < z) := by
      change ((N:ℤ)-1-r.x a < (N:ℤ)-z ↔ (N:ℤ)-1-r.x (a+1) < (N:ℤ)-z) ↔ _
      omega
    simp only [h]
    rfl

variable {z : ℤ} {a b : ℕ}

theorem scan_above (hab : a ≤ b) (hx : ∀ j, a ≤ j → j ≤ b → z ≤ r.x j) :
    scan r z b = scan r z a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [scan,if_pos (by have := hx i hi (by omega); have := hx (i+1) (by omega) le_rfl; omega)]
    exact ih fun j h k => hx j h (by omega)

theorem first_rise (hab : a ≤ b) (hbq : b ≤ q) (ha : r.x a < z)
    (hne : scan r z b ≠ scan r z a) :
    ∃ i, a < i ∧ i ≤ b ∧ z ≤ r.x i ∧ scan r z i = scan r z a ++ [r.y i] := by
  have down (i : ℕ) : r.x i < z ↔ (N:ℤ)-z ≤ r.dual.x i := by
    change r.x i < z ↔ (N:ℤ)-z ≤ (N:ℤ)-1-r.x i
    omega
  have ex : ∃ i, a ≤ i ∧ i ≤ b ∧ r.dual.x i < (N:ℤ)-z := by
    by_contra! all
    have h := scan_above r.dual hab all
    rw [scan_dual,scan_dual] at h
    exact hne h
  obtain ⟨i,hi,hib,hx,_,hist⟩ := r.dual.descend hbq ((down a).mp ha) ex
  have right : z ≤ r.x i := by have := down i; omega
  have left := (down _).mpr (hist (i-1) (by omega) (by omega))
  have h := scan_above r.dual (show a ≤ i-1 by omega)
    (fun j hj hj' => hist j hj (by omega))
  rw [scan_dual,scan_dual] at h
  refine ⟨i,hi,hib,right,?_⟩
  conv_lhs => rw [show i = i-1+1 by omega,scan]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),if_neg (by omega),h]

theorem last_fall (hab : a ≤ b) (hb : r.x b < z) (hne : scan r z b ≠ scan r z a) :
    ∃ i, a ≤ i ∧ i < b ∧ z ≤ r.x i ∧ scan r z b = scan r z i ++ [r.y (i+1)] := by
  induction b, hab using Nat.le_induction with
  | base => simp at hne
  | succ i hi ih =>
    by_cases h : r.x i < z
    · rw [scan,if_pos (by omega)] at hne ⊢
      obtain ⟨j,hj,hji,hx,hs⟩ := ih h hne
      exact ⟨j,hj,by omega,hx,hs⟩
    · exact ⟨i,hi,by omega,by omega,by rw [scan,if_neg (by omega)]⟩

end Langton.BoardUpper.Sharp
