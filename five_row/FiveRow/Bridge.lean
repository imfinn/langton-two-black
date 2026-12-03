import FiveRow.Grid
import FiveRow.Cell

namespace FiveRow.Cell

def entry (ms : List ℕ) (x : ℤ) (d : ℕ) : State :=
  ⟨ms, x, ↑(d % 5), if d < 5 then .east else .west⟩

private def initialTurn (m d : ℕ) :=
  turn m (↑(d % 5)) (if d < 5 then .east else .west)

/-- A finite local comparison of the transaction rule with the literal ant rule.
The first turn is vertical. A completed visit then has one horizontal turn. -/
private def Agrees (m d : ℕ) : Prop :=
  let r := initialTurn m d
  let output := move m d
  r.dx = 0 ∧
  match output.2 with
  | none => d = 4 → r.row = 5 ∧ r.heading = .north
  | some e =>
    let q := turn r.mask r.row r.heading
    0 ≤ r.row ∧ r.row < 5 ∧ e < 10 ∧ output.1 < 32 ∧
      q = ⟨output.1, if e < 5 then 1 else -1, ↑(e % 5), if e < 5 then .east else .west⟩

private instance (m d : ℕ) : Decidable (Agrees m d) := by
  unfold Agrees
  dsimp
  split <;> infer_instance

private theorem allAgree : ∀ m : Fin 32, ∀ d : Fin 10, Agrees m d := by decide

private theorem entry_inside {ms : List ℕ} {x : ℤ} {d : ℕ}
    (low : 0 ≤ x) (high : x < (ms.length : ℤ)) : (entry ms x d).inside = true := by
  simp [entry, State.inside, low, high, Nat.mod_lt d (by decide : 0 < 5)]
  omega

private theorem first_step {ms : List ℕ} {x : ℤ} {d : ℕ}
    (low : 0 ≤ x) (high : x < (ms.length : ℤ)) :
    step (entry ms x d) = place ms x (initialTurn (ms[x.toNat]?.getD 0) d) := by
  simp only [step, entry_inside low high, if_true]
  rfl

private theorem mask_at_lt {ms : List ℕ} (hm : ∀ m ∈ ms, m < 32) (i : ℕ) :
    ms[i]?.getD 0 < 32 := by
  cases h : ms[i]? with
  | none => decide
  | some v => exact hm v (List.mem_of_getElem? h)

private theorem mask_set {ms : List ℕ} {x : ℤ} (low : 0 ≤ x) (high : x < (ms.length : ℤ))
    (v : ℕ) : colMask (ms.set x.toNat v) = Function.update (colMask ms) x v := by
  funext i
  by_cases eq : i = x
  · subst i
    simp [colMask, not_lt_of_ge low, show x.toNat < ms.length by omega]
  · rw [Function.update_of_ne eq]
    by_cases neg : i < 0
    · simp [colMask, neg]
    · simp [colMask, neg, List.getElem?_set_ne (show x.toNat ≠ i.toNat by omega)]

private theorem first_exit_of_run_aux {reg : Finset ℤ} {goal x : ℤ} {mask : ℤ → ℕ} {d t : ℕ}
    (run : ColumnRun reg goal 4 mask x d t) :
    ∀ ms : List ℕ, reg = rectRegion ms.length → mask = colMask ms →
      (∀ m ∈ ms, m < 32) → d < 10 → FirstExitAt (entry ms x d) t goal 5 .north := by
  induction run with
  | @exit mask x d mem eq finalDigit out =>
    intro ms hreg hmask hm hd
    subst reg mask
    obtain ⟨low,high⟩ := mem_rectRegion.mp mem
    let m := ms[x.toNat]?.getD 0
    let r := initialTurn m d
    have atMask : colMask ms x = m := by simp [colMask, not_lt_of_ge low, m]
    rw [atMask] at out
    have ha := allAgree ⟨m, mask_at_lt hm _⟩ ⟨d,hd⟩
    change r.dx = 0 ∧ _ at ha
    have dx := ha.1
    have agree := ha.2
    simp only [out] at agree
    obtain ⟨y,h⟩ := agree finalDigit
    change r.row = 5 at y
    change r.heading = .north at h
    refine ⟨place ms x r, .cons (entry_inside low high) ?_, ?_, ?_, ?_, ?_⟩
    · rw [first_step low high]; exact .nil _
    · simp [State.inside, place, y]
    · simp [place, dx, eq]
    · exact y
    · exact h
  | @step mask x d e k mem out later ih =>
    intro ms hreg hmask hm hd
    subst reg mask
    obtain ⟨low,high⟩ := mem_rectRegion.mp mem
    let m := ms[x.toNat]?.getD 0
    let r := initialTurn m d
    let v := (move m d).1
    have atMask : colMask ms x = m := by simp [colMask, not_lt_of_ge low, m]
    rw [atMask] at out
    have ha := allAgree ⟨m, mask_at_lt hm _⟩ ⟨d,hd⟩
    change r.dx = 0 ∧ _ at ha
    have dx := ha.1
    have agree := ha.2
    simp only [out] at agree
    obtain ⟨yl,yh,eb,vb,q⟩ := agree
    change 0 ≤ r.row at yl
    change r.row < 5 at yh
    change turn r.mask r.row r.heading = _ at q
    let ms' := ms.set x.toNat v
    obtain ⟨f,p,fin⟩ := ih ms' (by simp [ms']) (by rw [atMask]; exact (mask_set low high v).symm)
      (by intro a ha; rcases List.mem_or_eq_of_mem_set ha with h | rfl; exact hm _ h; exact vb) eb
    have mid : (place ms x r).inside = true := by simp [State.inside, place, dx, low, high, yl, yh]
    have second : step (place ms x r) = entry ms' (nextColumn x e) e := by
      rw [step, if_pos mid]
      simp only [place, dx, add_zero, List.getElem?_set_self (show x.toNat < ms.length by omega), Option.getD_some]
      change place (ms.set x.toNat r.mask) x (turn r.mask r.row r.heading) = _
      rw [q]
      simp only [place, List.set_set, entry, nextColumn, ms', v]
      split <;> simp_all only [sub_eq_add_neg, ↓reduceIte]
    refine ⟨f, .cons (entry_inside low high) ?_, fin⟩
    rw [first_step low high]
    exact .cons mid (second ▸ p)

/-- A five-bit rectangular column execution ending on entry digit four is a literal
cell-by-cell first exit at the north edge, with the same number of updates. -/
theorem first_exit_of_columnRun {ms : List ℕ} {goal x : ℤ} {d t : ℕ}
    (run : ColumnRun (rectRegion ms.length) goal 4 (colMask ms) x d t)
    (masks : ∀ m ∈ ms, m < 32) (digit : d < 10) :
    FirstExitAt (entry ms x d) t goal 5 .north :=
  first_exit_of_run_aux run ms rfl rfl masks digit

end FiveRow.Cell
