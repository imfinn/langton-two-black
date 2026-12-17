import Langton.B91Film

/-! A replay witnesses convergence of every finite set of labelled observations
to observations on one finite recording at a time. -/
namespace Langton.F63.B91
open Filter
noncomputable section
open Classical

variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film}

structure Replay (A : ℕ → Recording R k D L) (x : Film) where
  n : ℕ → ℕ
  r : ∀ i, Fin (A (n i)).T
  agrees : ∀ w t, ∀ᶠ i in atTop, (A (n i)).root (r i) (w,t) = x (w,t)
  clean : ∀ w, x (w,.defect) = false
  bounded : ∀ w col, x (w,.black) = false → ∃ N, x (w,.heavy col N) = false

def Far (x : Film) (u v : Word) := ∀ m, x (u,.gap (u⁻¹*v) m) = true
def Same (x : Film) (u v : Word) := ¬ Far x u v ∧ ¬ Far x v u

def pos (x : Film) (v : Word) : Point :=
  if p : ∃ a, x (1,.atSite v a) = true then p.choose else 0

namespace Replay
variable (h : Replay A x)

abbrev idx (i : ℕ) (w : Word) := (A (h.n i)).move w (h.r i)
abbrev time (i : ℕ) (w : Word) := (h.idx i w).val

theorem good (w : Word) :
    ∀ᶠ i in atTop, Has (A (h.n i)).S (h.time i w) ∧ h.time i w + 1 < (A (h.n i)).T := by
  filter_upwards [h.agrees w .defect] with i a
  rw [h.clean] at a
  simpa [Recording.root, Recording.asks, time, idx] using a

theorem tick_time (w : Word) :
    ∀ᶠ i in atTop, h.time i (w*tick) = h.time i w + 1 := by
  filter_upwards [h.good w] with i a
  simp only [time, idx, Recording.move_mul, Recording.move_tick]
  exact Recording.rotate_val _ a.2

theorem star_time (i : ℕ) (w : Word) :
    h.idx i (w*star) = (A (h.n i)).partner (h.idx i w) := by
  simp only [idx, Recording.move_mul, Recording.move_star]

theorem ztime (w : Word) (z : ℤ) :
    ∀ᶠ i in atTop, (h.time i (w*tick^z) : ℤ) = h.time i w + z := by
  induction z using Int.induction_on with
  | hz => simp
  | hp n ih =>
    filter_upwards [ih,h.tick_time (w*tick^(n:ℤ))] with i a b
    rw [zpow_add, zpow_one, ← mul_assoc,b]; omega
  | hn n ih =>
    filter_upwards [ih,h.tick_time (w*tick^(-(n:ℤ)-1))] with i a b
    rw [mul_assoc, ← zpow_add_one, sub_add_cancel] at b
    omega

theorem gap (u v : Word) (m : ℕ) :
    ∀ᶠ i in atTop, (x (u,.gap (u⁻¹*v) m) = true ↔ h.time i u + m ≤ h.time i v) := by
  filter_upwards [h.agrees u (.gap (u⁻¹*v) m)] with i a
  rw [← a]
  simp [Recording.root, Recording.asks, ← Recording.move_mul, time, idx]


theorem far_time (u v : Word) (p : Far x u v) (m : ℕ) :
    ∀ᶠ i in atTop, h.time i u + m ≤ h.time i v :=
  (h.gap u v m).mono fun _ a => a.mp (p m)

private theorem dtime (u v : Word) (p : ¬ Far x u v)
    (b : x (u,.gap (u⁻¹*v) 0) = true) :
    ∃ m : ℕ, ∀ᶠ i in atTop, h.time i v = h.time i u + m := by
  unfold Far at p
  push_neg at p
  let j := Nat.find p
  have nj : x (u,.gap (u⁻¹*v) j) ≠ true := Nat.find_spec p
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro a; rw [a] at nj; contradiction)
  have yes : x (u,.gap (u⁻¹*v) (j-1)) = true :=
    not_not.mp (Nat.find_min p (show j-1 < j by omega))
  refine ⟨j-1,?_⟩
  filter_upwards [h.gap u v (j-1),h.gap u v j] with i a c
  have := a.mp yes
  have := mt c.mpr nj
  omega

theorem same_iff (u v : Word) :
    Same x u v ↔ ∃ z : ℤ, ∀ᶠ i in atTop, (h.time i v : ℤ) = h.time i u + z := by
  constructor
  · rintro ⟨p,q⟩
    by_cases b : x (u,.gap (u⁻¹*v) 0) = true
    · obtain ⟨m,t⟩ := h.dtime u v p b
      exact ⟨m,t.mono fun i e => by omega⟩
    · obtain ⟨i,a,c⟩ := ((h.gap u v 0).and (h.gap v u 0)).exists
      obtain ⟨m,t⟩ := h.dtime v u q (c.mpr (by have := mt a.mpr b;omega))
      exact ⟨-(m:ℤ),t.mono fun i e => by omega⟩
  · rintro ⟨z,t⟩
    constructor <;> intro p
    · obtain ⟨i,a,c⟩ := (t.and (h.far_time _ _ p (z.natAbs+1))).exists
      omega
    · obtain ⟨i,a,c⟩ := (t.and (h.far_time _ _ p (z.natAbs+1))).exists
      omega

end Replay
end
end Langton.F63.B91
