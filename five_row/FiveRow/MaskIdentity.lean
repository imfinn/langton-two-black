import FiveRow.Layout

namespace FiveRow

private def copies (a b k : ℕ) := (List.replicate k [a,b]).flatten

private theorem copies_succ (a b k : ℕ) : copies a b (k+1) = [a,b] ++ copies a b k := by
  simp [copies, List.replicate_succ]

private theorem copies_reverse (a b k : ℕ) : (copies a b k).reverse = copies b a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ, List.reverse_append, ih]
    change copies b a k ++ [b,a] = (List.replicate (k+1) [b,a]).flatten
    rw [List.replicate_succ']
    simp [copies]

private theorem westPairMasks (i r : ℕ) :
    (westPairs i r).map Prod.fst = copies 7 17 (r+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [westPairs, copies_succ, ih, wp]

private theorem eastPairMasks (b : Bool) (i r : ℕ) :
    (eastPairs b i r).map Prod.fst = copies 14 24 (r+1) := by
  induction r generalizing i with
  | zero => cases b <;> rfl
  | succ r ih => cases b <;> simp [eastPairs, copies_succ, ih, ep]

private def rawWest (u : ℕ) := copies 17 7 (u+2) ++ (if u+2 > 2 then [8,22] else [8,18])
private def rawEast (u : ℕ) := copies 14 24 (u+1) ++ (if u+1 > 1 then [10,30,11,30] else [10,30,8,24,13,26])

private theorem westHistory (u : ℕ) :
    (((List.range (u+1)).reverse).flatMap rawWest).reverse =
      [18,8] ++ (westEarlier u).map Prod.fst ++ copies 7 17 (u+2) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [List.range_succ, List.reverse_append, List.flatMap_append, List.reverse_append, ih]
    have h : u+1+2 > 2 := by omega
    simp [rawWest, h, copies_reverse, westEarlier, westPairMasks, wd, List.append_assoc]

private theorem eastHistory (u : ℕ) :
    (eastInner u).map Prod.fst = ((List.range (u+1)).reverse).flatMap rawEast := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [List.range_succ, List.reverse_append, List.flatMap_append]
    have h : u+1+1 > 1 := by omega
    simp [eastInner, eastPairMasks, ih, eastDel, ed, rawEast, h, List.append_assoc]

/-- The masks in the chronological certificate are exactly the masks in the
independent center-outward recipe used by the literal one-step simulator. -/
theorem layout_masks (t : ℕ) : (layout t).map Prod.fst = initialMasks (t+4) := by
  change (layout t).map Prod.fst =
    ([13,11,22] ++ ((List.range (t+3)).reverse.flatMap rawWest) ++ [17,7,9,22]).reverse ++
      ([30,10,30,11,30] ++ ((List.range (t+3)).reverse.flatMap rawEast))
  rw [List.reverse_append, List.reverse_append, westHistory (t+2)]
  rw [List.range_succ (n := t+2), List.reverse_append, List.flatMap_append, ← eastHistory (t+1)]
  have h : t+2+1 > 1 := by omega
  simp [layout, westHalf, eastHalf, westCap, eastCenter, eastDel, wcap, wd, wm, em, ed,
    westPairMasks, eastPairMasks, rawEast, h, List.append_assoc]

private theorem mask_copies {m a b k : ℕ} (hm : m ∈ copies a b k) : m = a ∨ m = b := by
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hm
  have eq := (List.mem_replicate.mp hl).2
  subst l
  simpa using hm

private theorem raw_masks {m k : ℕ} (h : m ∈ rawWest k ∨ m ∈ rawEast k) : m < 32 := by
  rcases h with hw | he
  · rcases List.mem_append.mp hw with hp | hd
    · rcases mask_copies hp with rfl | rfl <;> decide
    · split at hd <;> simp_all <;> omega
  · rcases List.mem_append.mp he with hp | hd
    · rcases mask_copies hp with rfl | rfl <;> decide
    · split at hd <;> simp_all <;> omega

theorem initialMasks_bound (n : ℕ) : ∀ m ∈ initialMasks n, m < 32 := by
  intro m h
  change m ∈ ([13,11,22] ++ ((List.range (n-1)).reverse.flatMap rawWest) ++ [17,7,9,22]).reverse ++
    ([30,10,30,11,30] ++ ((List.range (n-1)).reverse.flatMap rawEast)) at h
  simp only [List.mem_append, List.mem_reverse, List.mem_flatMap] at h
  rcases h with ((h | ⟨k, _, hk⟩) | h) | (h | ⟨k, _, hk⟩)
  · simp at h; omega
  · exact raw_masks (Or.inl hk)
  · simp at h; omega
  · simp at h; omega
  · exact raw_masks (Or.inr hk)

end FiveRow
