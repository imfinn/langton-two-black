import Langton.EscapeClock

/-! ## A qualitative compact return clock for both temporal orientations

The finite roster argument in F63 §2 bounds *existing* first returns without
deciding whether a given launch ever returns. It therefore gives an existence
bound. It does not implement the terminating race for restricted launches.

The opening board can be infinite. We only need agreement at sites occurring
strictly before the first return. Running the physical inverse gives the same
statement from the terminal board, centered at the actual last read site.
-/

namespace Langton.F63

def sup (p q : Point) : ℕ := max (p.1-q.1).natAbs (p.2-q.2).natAbs

theorem sup_symm (p q : Point) : sup p q = sup q p := by
  unfold sup
  omega

theorem sup_run (c : State) (i j : ℕ) (h : i ≤ j) :
    sup (run c j).pos (run c i).pos ≤ j-i := by
  have e := escapeRadius_le_time (run c i) (j-i)
  unfold escapeRadius relPos at e
  rw [← run_add, Nat.add_sub_of_le h] at e
  exact e

/-- The only opening black sites constrained by the clock are those touched
below time n. No assumption on the color of the returning site is needed. -/
def AtClock (H : ℕ → ℕ) (s : State) (n : ℕ) : Prop :=
  ∀ b : ℕ, 0 < n → (run s n).pos = s.pos →
    (∀ i, 0 < i → i < n → (run s i).pos ≠ s.pos) →
    (∀ i, i < n → s.board (run s i).pos = true → sup (run s i).pos s.pos ≤ b) →
    n ≤ H b

def Clock (H : ℕ → ℕ) : Prop := ∀ (s : State) (n : ℕ), AtClock H s n

def box (b : ℕ) : Finset Point :=
  let J := Finset.Icc (-(b : ℤ)) (b : ℤ)
  J ×ˢ J

abbrev Mask (b : ℕ) := Dir × (↥(box b) → Bool)

/-- Recenter the launch and whiten the complement of the square. -/
def encode (b : ℕ) (s : State) : Mask b :=
  (s.dir, fun z => s.board (s.pos + z.val))

def launch (b : ℕ) (m : Mask b) : State :=
  ⟨fun z => if h : z ∈ box b then m.2 ⟨z,h⟩ else false, 0, m.1⟩

theorem clipped_prefix (s : State) (n b : ℕ)
    (h : ∀ i, i < n → s.board (run s i).pos = true → sup (run s i).pos s.pos ≤ b) :
    Prefix s (launch b (encode b s)) n := by
  induction n with
  | zero => exact prefix_of_word _ _ 0 rfl (by intro i hi; omega)
  | succ n ih =>
    have p := ih (fun i hi => h i (by omega))
    apply p.extend
    rw [read_eq_relInk, read_eq_relInk, ← (p.1 n le_rfl).1]
    apply relInk_eq_of_history
    · have eq : s.pos + relPos s n = (run s n).pos := by unfold relPos; abel
      simp only [relInk, run, launch, encode, zero_add, eq]
      split
      · rfl
      · next hn =>
        by_contra! e
        have inside := h n (by omega) (by simpa using e)
        apply hn
        simp only [box, Finset.mem_product, Finset.mem_Icc, relPos, Prod.fst_sub, Prod.snd_sub]
        unfold sup at inside
        omega
    · exact fun i hi => (p.1 i hi.le).1

private theorem first_exists_bound (c : State) :
    ∃ t : ℕ, ∀ n : ℕ, 0 < n → (run c n).pos = c.pos →
      (∀ i, 0 < i → i < n → (run c i).pos ≠ c.pos) → n ≤ t := by
  by_cases h : ∃ t : ℕ, 0 < t ∧ (run c t).pos = c.pos
  · obtain ⟨t,ht,he⟩ := h
    exact ⟨t, fun _ _ _ first => le_of_not_gt fun lt => first t ht lt he⟩
  · exact ⟨0, fun n hn he _ => (h ⟨n,hn,he⟩).elim⟩

/-- Existence of a uniform bound over the finite set of compact masks. -/
theorem clock_exists : ∃ H : ℕ → ℕ, Clock H := by
  classical
  choose t ht using first_exists_bound
  refine ⟨fun b => Finset.univ.sup (fun m : Mask b => t (launch b m)), ?_⟩
  intro s n b hn he first h
  let c := launch b (encode b s)
  have p := clipped_prefix s n b h
  have eq (i : ℕ) (hi : i ≤ n) : (run s i).pos = s.pos ↔ (run c i).pos = c.pos := by
    rw [← sub_eq_zero (a := (run s i).pos) (b := s.pos), ← sub_eq_zero (a := (run c i).pos) (b := c.pos)]
    exact eq_iff_eq_cancel_right.mpr (p.1 i hi).1
  refine (ht c n hn ((eq n le_rfl).mp he) ?_).trans
    (Finset.le_sup (f := fun m : Mask b => t (launch b m)) (Finset.mem_univ (encode b s)))
  exact fun i pos lt hret => first i pos lt ((eq i lt.le).mpr hret)


private def opposite (d : Dir) : Dir := left (left d)

private theorem opposite_vec (d : Dir) : vec (opposite d) = - vec d := by
  cases d <;> decide

private theorem undo_turn (b : Bool) (d : Dir) :
    turn (!b) (opposite (turn b d)) = opposite d := by
  cases b <;> cases d <;> rfl

/-- From the board *after* a move, step back onto the site that was read. -/
def inverse (s : State) : State := ⟨s.board, s.pos - vec s.dir, opposite s.dir⟩

theorem inverse_step (s : State) : step (inverse (step s)) = inverse s := by
  simp only [inverse, step, add_sub_cancel_right, if_true, undo_turn, opposite_vec,
    ← sub_eq_add_neg]
  congr 1
  funext p
  by_cases hp : p = s.pos <;> simp [hp]

theorem inverse_pos (s : State) : (inverse (step s)).pos = s.pos := by
  simp [step,inverse]

theorem inverse_run (s : State) (n i : ℕ) (hi : i ≤ n) :
    run (inverse (run s (n+1))) i = inverse (run s (n-i+1)) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run, ih (by omega), run, inverse_step]
    rw [show n-i = n-(i+1)+1 by omega]

theorem inverse_run_pos (s : State) (n i : ℕ) (hi : i ≤ n) :
    (run (inverse (run s (n+1))) i).pos = (run s (n-i)).pos := by
  rw [inverse_run _ _ _ hi, run, inverse_pos]

/-- The inverse clock is centered at the last read site, and the opening
board of that clock is the board *after* the read at n. -/
theorem reverse_clock {H : ℕ → ℕ} (s : State) (n b : ℕ)
    (h : AtClock H (inverse (run s (n+1))) n)
    (hn : 0 < n) (he : (run s n).pos = s.pos)
    (first : ∀ i, 0 < i → i < n → (run s i).pos ≠ s.pos)
    (inside : ∀ i, 0 < i → i ≤ n → (run s (n+1)).board (run s i).pos = true →
      sup (run s i).pos s.pos ≤ b) : n ≤ H b := by
  have endPos : (inverse (run s (n+1))).pos = s.pos := by
    rw [run, inverse_pos, he]
  apply h b hn
  · rw [inverse_run_pos s n n le_rfl, Nat.sub_self, run, endPos]
  · intro i hi lt
    rw [inverse_run_pos _ _ _ lt.le, endPos]
    exact first _ (by omega) (by omega)
  · intro i lt
    rw [inverse_run_pos _ _ _ lt.le, endPos]
    exact inside (n-i) (by omega) (by omega)


/-- An interval with no read at p preserves the bit there. -/
theorem unchanged (c : State) (p : Point) {a b : ℕ} (h : a ≤ b)
    (gap : ∀ i, a ≤ i → i < b → (run c i).pos ≠ p) :
    (run c b).board p = (run c a).board p := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    have q := (gap b (by omega) (by omega)).symm
    rw [run, step]
    simp only [if_neg q]
    exact ih (by omega) (fun i ha hb => gap i ha (by omega))

theorem first_in (c : State) (w q : ℕ) (h : w ≤ q) :
    ∃ t, w ≤ t ∧ t ≤ q ∧ (run c t).pos = (run c q).pos ∧
      ∀ j, w ≤ j → j < t → (run c j).pos ≠ (run c t).pos := by
  have e : ∃ i, w ≤ i ∧ (run c i).pos = (run c q).pos := ⟨q,h,rfl⟩
  obtain ⟨lo,eq⟩ := Nat.find_spec e
  refine ⟨Nat.find e, lo, Nat.find_min' e ⟨h,rfl⟩, eq, ?_⟩
  exact fun j hj lt bad => Nat.find_min e lt ⟨hj,bad.trans eq⟩

theorem last_in (c : State) (q r : ℕ) (h : q ≤ r) :
    ∃ t, q ≤ t ∧ t ≤ r ∧ (run c t).pos = (run c q).pos ∧
      ∀ j, t < j → j ≤ r → (run c j).pos ≠ (run c t).pos := by
  let s := (Finset.Icc q r).filter (fun i => (run c i).pos = (run c q).pos)
  have e : s.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,h⟩,rfl⟩⟩
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp (s.max'_mem e)
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
  refine ⟨s.max' e,lo,hi,eq,?_⟩
  intro j lt le bad
  have jm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo.trans lt.le,le⟩,bad.trans eq⟩
  exact not_le_of_gt lt (Finset.le_max' s j jm)

private theorem return_shift (c : State) (w r : ℕ)
    (lt : w < r) (eq : (run c r).pos = (run c w).pos)
    (gap : ∀ j, w < j → j < r → (run c j).pos ≠ (run c w).pos) :
    (run (run c w) (r-w)).pos = (run c w).pos ∧
      ∀ i, 0 < i → i < r-w → (run (run c w) i).pos ≠ (run c w).pos := by
  constructor
  · rw [← run_add,Nat.add_sub_of_le lt.le,eq]
  · intro i hi hi'
    rw [← run_add]
    exact gap _ (by omega) (by omega)


/-- A long first return needs an opening Black paid far from the writer.
The first visit in the interval is the actual eraser. -/
theorem far_before {H : ℕ → ℕ} (c : State) (w r b : ℕ)
    (clock : AtClock H (run c w) (r-w))
    (lt : w < r) (eq : (run c r).pos = (run c w).pos)
    (gap : ∀ j, w < j → j < r → (run c j).pos ≠ (run c w).pos)
    (big : H b < r-w) :
    ∃ t, w < t ∧ t < r ∧ b < sup (run c t).pos (run c w).pos ∧ read c t = true ∧
      (∀ j, w ≤ j → j < t → (run c j).pos ≠ (run c t).pos) := by
  obtain ⟨hit, first⟩ := return_shift c w r lt eq gap
  by_contra no
  apply not_le_of_gt big
  apply clock b (by omega) hit first
  intro i hi
  rw [← run_add]
  intro black
  by_contra! far
  obtain ⟨t,lo,hi',he,clear⟩ := first_in c w (w+i) (by omega)
  rw [← he] at black far
  have strict : w < t := by
    by_contra! le
    obtain rfl : t = w := by omega
    simp [sup] at far
  apply no
  refine ⟨t,strict,by omega,far,?_,clear⟩
  exact (unchanged c _ lo clear).trans black

/-- A long first return needs a final White write left far from the eraser.
The last visit in the interval is the actual writer. -/
theorem far_after {H : ℕ → ℕ} (c : State) (w r b : ℕ)
    (clock : AtClock H (inverse (run (run c w) ((r-w)+1))) (r-w))
    (lt : w < r) (eq : (run c r).pos = (run c w).pos)
    (gap : ∀ j, w < j → j < r → (run c j).pos ≠ (run c w).pos)
    (big : H b < r-w) :
    ∃ t, w < t ∧ t < r ∧ b < sup (run c t).pos (run c w).pos ∧ read c t = false ∧
      (∀ j, t < j → j ≤ r → (run c j).pos ≠ (run c t).pos) := by
  obtain ⟨hit, first⟩ := return_shift c w r lt eq gap
  by_contra no
  apply not_le_of_gt big
  apply reverse_clock (run c w) (r-w) b clock (by omega) hit first
  intro i hi le
  rw [← run_add, ← run_add, show w+(r-w+1) = r+1 by omega]
  intro black
  by_contra! far
  obtain ⟨t,lo,hi',he,clear⟩ := last_in c (w+i) r (by omega)
  rw [← he] at black far
  have strict : t < r := by
    by_contra! ge
    obtain rfl : t = r := by omega
    rw [eq] at far
    simp [sup] at far
  apply no
  refine ⟨t,by omega,strict,far,?_,clear⟩
  have e := unchanged c (run c t).pos (a:=t+1) (b:=r+1) (by omega)
    (fun j hj hj' => clear j (by omega) (by omega))
  rw [e] at black
  simpa [run,step,read] using black

end Langton.F63

