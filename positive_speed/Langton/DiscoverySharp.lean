import Langton.DiscoverySound

/-! The sharp family uses K isolated markers on the positive vertical axis.
Each eight-update block consumes one marker and leaves the next inlet. -/

namespace Langton.Discovery

def markers (k : ℕ) : Finset Point :=
  (Finset.range k).image (fun i : ℕ => ((0 : ℤ), 2 * (i : ℤ) + 2))

def markedStart (k : ℕ) : State :=
  ⟨fun p => decide (p.1 = 0 ∧ 0 < p.2 ∧ p.2 % 2 = 0 ∧ p.2 ≤ 2 * (k : ℤ)),
   0, .east⟩

theorem markers_card (k : ℕ) : (markers k).card = k := by
  rw [markers, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  simp at h
  omega

theorem markedStart_board (k : ℕ) (p : Point) :
    (markedStart k).board p = true ↔ p ∈ markers k := by
  obtain ⟨x, y⟩ := p
  simp [markedStart, markers]
  constructor
  · intro h
    refine ⟨(y - 2).toNat / 2, ?_⟩
    omega
  · rintro ⟨i, hi, hx, hy⟩
    omega

private def added (y : ℤ) : Finset Point :=
  {(-1,y+1), (-1,y+2), (0,y+2), (0,y+3), (1,y+3), (1,y+2)}

private def finish (y : ℤ) : Finset Point :=
  {(-1,y+1), (-1,y+2), (0,y+2)}

private def inside (y : ℤ) (p : Point) : Prop :=
  p.2 ≤ y ∨ (p.2 = y+1 ∧ 0 ≤ p.1)

private def inlet (a : State) (y : ℤ) :=
  a.pos = (0,y) ∧ a.dir = .west ∧ a.board (0,y) = false ∧ a.board (0,y+1) = true

private theorem sites_succ (c : State) (n : ℕ) :
    sites c (n+1) = insert (head c n) (sites c n) := by
  simp [sites, Finset.range_add_one]

private theorem sites_zero (c : State) : sites c 0 = ∅ := by simp [sites]

private theorem sites_add (c : State) (m n : ℕ) :
    sites c (m+n) = sites c m ∪ sites (run c m) n := by
  induction n with
  | zero => simp [sites_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, sites_succ, ih, sites_succ]
    simp [head, run_add, Finset.union_insert]

private theorem size_added (y : ℤ) : (added y).card = 6 := by
  simp (disch := simp) [added, Finset.card_insert_of_not_mem]

private theorem size_finish (y : ℤ) : (finish y).card = 3 := by
  simp (disch := simp) [finish, Finset.card_insert_of_not_mem]

private theorem outside {p : Point} {y : ℤ} (h : p ∈ added y) : ¬ inside y p := by
  simp [added] at h
  rcases h with h|h|h|h|h|h <;> subst p <;> simp [inside]

private theorem body (a : State) (y : ℤ) (hi : inlet a y)
    (h₁ : a.board (-1,y+1) = false) (h₂ : a.board (-1,y+2) = false)
    (h₃ : a.board (0,y+2) = true) (h₄ : a.board (0,y+3) = false)
    (h₅ : a.board (1,y+3) = false) (h₆ : a.board (1,y+2) = false) :
    inlet (run a 8) (y+2) ∧
      sites a 8 = insert (0,y+1) (insert (0,y) (added y)) := by
  obtain ⟨b, p, d⟩ := a
  rcases hi with ⟨hp, hd, h₇, h₈⟩
  dsimp only at hp hd h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  subst p d
  norm_num [inlet, sites_succ, sites_zero, head, run, step, turn, left, right, vec,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, add_assoc, added]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto


private theorem tail_piece (a : State) (y : ℤ) (hi : inlet a y)
    (h₁ : a.board (-1,y+1) = false) (h₂ : a.board (-1,y+2) = false) :
    sites a 5 = insert (0,y+1) (insert (0,y) (finish y)) := by
  obtain ⟨b, p, d⟩ := a
  rcases hi with ⟨hp, hd, h₇, h₈⟩
  dsimp only at hp hd h₁ h₂ h₇ h₈
  subst p d
  norm_num [sites_succ, sites_zero, head, run, step, turn, left, right, vec,
    h₁, h₂, h₇, h₈, add_assoc, finish]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private def stage (k i : ℕ) : Prop :=
  let y := 2 * (i : ℤ)
  let n := 8 * i + 8
  let c := markedStart k
  let S := sites c n
  inlet (run c n) y ∧ (0,y) ∈ S ∧ (0,y+1) ∈ S ∧
    (∀ p ∈ S, inside y p) ∧ S.card = 6 * i + 7



private theorem header (b : Point → Bool) (y : ℤ)
    (h₁ : b (0,y) = false) (h₂ : b (0,y-1) = false) (h₃ : b (-1,y-1) = false)
    (h₄ : b (-1,y) = false) (h₅ : b (0,y+1) = false) (h₆ : b (1,y+1) = false)
    (h₇ : b (1,y) = false) :
    let a : State := ⟨b, (0,y), .east⟩
    inlet (run a 8) y ∧
      sites a 8 = {(1,y),(1,y+1),(0,y+1),(0,y),(-1,y),(-1,y-1),(0,y-1)} := by
  simp only [sub_eq_add_neg] at h₂ h₃ ⊢
  norm_num [inlet, sites_succ, sites_zero, head, run, step, turn, left, right,
    vec, h₁, h₂, h₃, h₄, h₅, h₆, h₇, add_assoc]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem initial (k : ℕ) : stage k 0 := by
  have hh := header (markedStart k).board 0 (by simp [markedStart]) (by simp [markedStart])
    (by simp [markedStart]) (by simp [markedStart]) (by simp [markedStart])
    (by simp [markedStart]) (by simp [markedStart])
  have he : sites (markedStart k) 8 =
      {(1,0),(1,1),(0,1),(0,0),(-1,0),(-1,-1),(0,-1)} := hh.2
  simp only [stage, Nat.cast_zero, mul_zero, zero_add, he]
  refine ⟨hh.1, by simp, by simp, ?_, by decide +kernel⟩
  simp [inside]


private theorem untouched {k n : ℕ} {y : ℤ}
    (hs : ∀ p ∈ sites (markedStart k) n, inside y p)
    {p : Point} (hp : p ∈ added y) :
    (run (markedStart k) n).board p = (markedStart k).board p := by
  apply board_untouched (a := 0) (Nat.zero_le n)
  intro i _ hi he
  exact outside hp (hs p (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he⟩))

private theorem onestep {k i : ℕ} (hi : i < k) (hh : stage k i) : stage k (i+1) := by
  let y := 2 * (i : ℤ)
  let n := 8 * i + 8
  let c := markedStart k
  obtain ⟨hin, h₀, h₁, hbox, hcard⟩ := hh
  have hbody : inlet (run (run c n) 8) (y+2) ∧
      sites (run c n) 8 = insert (0,y+1) (insert (0,y) (added y)) := by
    apply body _ _ hin
    all_goals
      rw [untouched hbox (by simp [added])]
      simp [markedStart, y] <;> omega
  have hd : Disjoint (sites c n) (added y) :=
    Finset.disjoint_left.mpr fun p h hp => outside hp (hbox p h)
  have hs : sites c (n+8) = sites c n ∪ added y := by
    rw [sites_add, hbody.2, Finset.union_insert, Finset.union_insert,
      Finset.insert_eq_of_mem (Finset.mem_union_left _ h₀),
      Finset.insert_eq_of_mem (Finset.mem_union_left _ h₁)]
  change inlet (run c (8*(i+1)+8)) (2*((i+1:ℕ):ℤ)) ∧ _
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, show 8*i+8 = n from rfl,
    show 2*(i:ℤ) = y from rfl, show markedStart k = c from rfl, hs, run_add c n 8]
  refine ⟨hbody.1, by simp [added], by simp [added, add_assoc], ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · have : inside y p := hbox p h
      unfold inside at *
      omega
    · simp [added] at h
      rcases h with h|h|h|h|h|h <;> subst p <;> simp [inside] <;> omega
  · rw [Finset.card_union_of_disjoint hd, size_added]
    change (sites c n).card = _ at hcard
    omega

private theorem at_stage {k i : ℕ} (hi : i ≤ k) : stage k i := by
  induction i with
  | zero => exact initial k
  | succ i ih => exact onestep hi (ih (by omega))


/-- For every stock of K initial black cells, equality holds at 8K+13
reads. The proof follows the actual states and distinct-site sets. -/
theorem markedStart_sites (k : ℕ) :
    (sites (markedStart k) (8*k+13)).card = 6*k+10 := by
  let y := 2 * (k : ℤ)
  let n := 8*k+8
  let c := markedStart k
  obtain ⟨hin, h₀, h₁, hbox, hcard⟩ := at_stage (le_refl k)
  have ht : sites (run c n) 5 = insert (0,y+1) (insert (0,y) (finish y)) := by
    apply tail_piece _ _ hin
    all_goals
      rw [untouched hbox (by simp [added])]
      simp [markedStart]
  have hd : Disjoint (sites c n) (finish y) := by
    apply Finset.disjoint_left.mpr
    intro p h hp
    have ha : p ∈ added y := by
      simp [finish] at hp
      simp [added]
      tauto
    exact outside ha (hbox p h)
  change (sites c (n+5)).card = 6*k+10
  rw [sites_add, ht, Finset.union_insert, Finset.union_insert,
    Finset.insert_eq_of_mem (Finset.mem_union_left _ h₀),
    Finset.insert_eq_of_mem (Finset.mem_union_left _ h₁),
    Finset.card_union_of_disjoint hd, size_finish]
  change (sites c n).card = _ at hcard
  omega

theorem discovery_bound_attained (k : ℕ) :
    ∃ (c : State) (s : Finset Point), (∀ p, c.board p = true ↔ p ∈ s) ∧
      s.card = k ∧ (sites c (8*k+13)).card = (8*k+13+7)/2 + 2*k := by
  refine ⟨markedStart k, markers k, markedStart_board k, markers_card k, ?_⟩
  rw [markedStart_sites]
  omega

end Langton.Discovery
