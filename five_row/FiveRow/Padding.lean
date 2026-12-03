import FiveRow.Cell

namespace FiveRow.Cell

/-- Keep the original columns, adding the supplied masks at the east edge. -/
def pad (s : State) (extra : List ℕ) : State := { s with masks := s.masks ++ extra }

private theorem inside_pad {s : State} (extra : List ℕ) (h : s.inside = true) :
    (pad s extra).inside = true := by
  simp only [State.inside, decide_eq_true_eq] at *
  simp only [pad, List.length_append, Nat.cast_add]
  omega

private theorem step_pad {s : State} (extra : List ℕ) (h : s.inside = true) :
    step (pad s extra) = pad (step s) extra := by
  have bounds := h
  simp only [State.inside, decide_eq_true_eq] at bounds
  have i : s.x.toNat < s.masks.length := by omega
  rw [step, if_pos (inside_pad extra h), step, if_pos h]
  simp [place, pad, List.getElem?_append_left i, List.set_append_left _ _ i]

theorem Path.pad_right {s f : State} {t : ℕ} (p : Path s t f) (extra : List ℕ) :
    Path (pad s extra) t (pad f extra) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih =>
    apply Path.cons (inside_pad extra h)
    rw [step_pad extra h]
    exact ih

/-- Any rightward padding preserves both time and pose of a vertical first exit. -/
theorem FirstExitAt.pad_right {s : State} {t : ℕ} {x y : ℤ} {h : Heading}
    (p : FirstExitAt s t x y h) (vertical : y < 0 ∨ 5 ≤ y) (extra : List ℕ) :
    FirstExitAt (pad s extra) t x y h := by
  obtain ⟨f, path, _, fx, fy, fh⟩ := p
  refine ⟨pad f extra, path.pad_right extra, ?_, fx, fy, fh⟩
  simp only [State.inside, decide_eq_false_iff_not, pad, fy]
  omega

end FiveRow.Cell
