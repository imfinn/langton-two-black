import Langton.DiscoveryDeficitTrace
import Langton.DiscoverySound

/-! Sum the local charge inequalities, including intervals with exceptional
letters, and bound the span of each diagonal. -/
namespace Langton.Discovery.Deficit

/-- The signed gap from half of the update count. -/
def gap (c : State) (n : ℕ) : ℤ := (n : ℤ) - 2 * (sites c n).card

/-- First black discoveries plus the one possible first return to the root. -/
def events (c : State) (n : ℕ) : ℤ :=
  (firstBlack c n : ℤ) + if (history c n).1 then 1 else 0

private theorem site_step (c : State) (n : ℕ) :
    (sites c (n+1)).card = (sites c n).card + if (label c n).1 = .first then 1 else 0 := by
  have hi : sites c (n+1) = insert (head c n) (sites c n) := by
    simp [sites, Finset.range_add_one]
  simp only [hi, first_iff_not_mem]
  by_cases hh : head c n ∈ sites c n
  · simp [hh]
  · simp [hh]

private theorem events_step (c : State) (n : ℕ) :
    events c n ≤ events c (n+1) ∧
      (events c n = events c (n+1) → label c n ∈ plain) := by
  have h₁ := firstColors c n
  have h₂ := firstColors c (n+1)
  have h₃ := site_step c n
  have h₄ := balance_succ c n
  have h₅ := (Bool.and_eq_true_iff.mp (admitted c n)).1
  unfold events
  rw [history_succ]
  unfold balance at h₄
  generalize (label c n) = a at h₃ h₄ h₅ ⊢
  rcases a with ⟨m,b⟩
  cases m <;> cases b <;> cases h : (history c n).1 <;>
    simp [advance, h, plain, signed] at h₃ h₄ h₅ ⊢ <;> omega

private theorem events_mono (c : State) : Monotone (events c) :=
  monotone_nat_of_le_succ fun n => (events_step c n).1

private theorem clean_of_eq {c : State} {s : ℕ}
    (he : events c s = events c (s+13)) : Clean c s := by
  intro i hi
  apply (events_step c _).2
  have h₁ := events_mono c (by omega : s ≤ s+i)
  have h₂ := events_mono c (by omega : s+i+1 ≤ s+13)
  have h₃ := (events_step c (s+i)).1
  omega

def windowEvents (c : State) (s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 13, events c (s+i)

private theorem window_shift (c : State) (s : ℕ) :
    windowEvents c (s+1) + events c s = windowEvents c s + events c (s+13) := by
  have h := Finset.sum_range_succ' (fun i => events c (s+i)) 13
  rw [Finset.sum_range_succ] at h
  simpa [windowEvents, Nat.add_assoc, Nat.add_comm 1] using h.symm

/-- A buffer to pay for every possible 13-window containing a bad letter. -/
def budget (t : Cost) (c : State) (s : ℕ) : ℤ :=
  36 + 2 * gap c (s+12) + 13 * windowEvents c s - price t (word c s 12)

private theorem price_bounds (t : Cost) (w : List Label) : 0 ≤ price t w ∧ price t w ≤ 10 := by
  unfold price
  omega

private theorem budget_step {t : Cost} (ht : checks t = true) (c : State) (s : ℕ) :
    budget t c s ≤ budget t c (s+1) ∧
      (∀ f, Record c f (s+3) → budget t c s + 1 ≤ budget t c (s+1)) := by
  have hs := window_shift c s
  have hg : 2 * gap c (s+1+12) = 2 * gap c (s+12) -
      (if (label c (s+12)).1 = .first then 2 else -2) := by
    rw [show s+1+12 = s+12+1 by omega]
    unfold gap
    rw [site_step]
    split <;> omega
  unfold budget
  rw [hg]
  by_cases he : events c s = events c (s+13)
  · have hc := clean_of_eq he
    have h := local_check ht hc
    constructor
    · have hc₀ : 0 ≤ (if charge (word c s 13) then (1 : ℤ) else 0) := by split <;> omega
      omega
    · intro f hr
      rw [if_pos (charged hc hr)] at h
      omega
  · have hm := events_mono c (by omega : s ≤ s+13)
    have h₁ := price_bounds t (word c s 12)
    have h₂ := price_bounds t (word c (s+1) 12)
    split <;> constructor
    all_goals omega

private theorem initial_budget (t : Cost) (c : State) : 2 ≤ budget t c 0 := by
  have hp := price_bounds t (word c 0 12)
  have hh : (sites c 12).card ≤ 12 :=
    le_trans Finset.card_image_le (by simp)
  have hw : 0 ≤ windowEvents c 0 := by
    apply Finset.sum_nonneg
    intro i _
    unfold events
    split <;> omega
  unfold budget gap
  simp only [zero_add]
  omega

private def opposite (f : Normal) : Normal := (!f.1,!f.2)

private theorem negate_level (f : Normal) (p : Point) :
    level (opposite f) p = -level f p := by
  rcases f with ⟨u,v⟩
  cases u <;> cases v <;> simp [opposite, level] <;> omega

def Controls (t : Cost) (c : State) (s : ℕ) : Prop :=
  ∀ (f : Normal) i j, i < s+3 → j < s+3 →
    level f (head c i) - level f (head c j) ≤ budget t c s

private theorem extension {t : Cost} (ht : checks t = true) {c : State} {s : ℕ}
    (ih : Controls t c s) (f : Normal) (j : ℕ) (hj : j < s+3) :
    level f (head c (s+3)) - level f (head c j) ≤ budget t c (s+1) := by
  obtain ⟨hmono, hrec⟩ := budget_step ht c s
  by_cases hr : Record c f (s+3)
  · have hp := ih f (s+2) j (by omega) hj
    have hm := hrec f hr
    have hn := level_succ f c (s+2)
    rw [show s+2+1 = s+3 by omega] at hn
    omega
  · unfold Record at hr
    push_neg at hr
    obtain ⟨i, hi, he⟩ := hr
    have hp := ih f i j hi hj
    omega

theorem budget_controls {t : Cost} (ht : checks t = true) (c : State) (s : ℕ) :
    Controls t c s := by
  induction s with
  | zero =>
    intro f i j hi hj
    have hb := initial_budget t c
    have h₀ := level_succ f c 0
    have h₁ := level_succ f c 1
    have h₂ := level_succ (opposite f) c 0
    have h₃ := level_succ (opposite f) c 1
    simp only [negate_level] at h₂ h₃
    norm_num at h₀ h₁ h₂ h₃
    interval_cases i <;> interval_cases j <;> omega
  | succ s ih =>
    intro f i j hi hj
    have hm := (budget_step ht c s).1
    by_cases hi' : i < s+3
    · by_cases hj' : j < s+3
      · exact le_trans (ih f i j hi' hj') hm
      · rw [show j = s+3 by omega]
        have h := extension ht ih (opposite f) i hi'
        simp only [negate_level] at h
        omega
    · rw [show i = s+3 by omega]
      by_cases hj' : j < s+3
      · exact extension ht ih f j hj'
      · have hp := ih f 0 0 (by omega) (by omega)
        rw [show j = s+3 by omega]
        omega

/-- All effects of the starting ink and the two ends are additive. -/
def width (c : State) (n : ℕ) (k : ℕ) : ℤ :=
  60 + 2 * gap c n + 169 * ((k : ℤ) + 1)

private theorem budget_le (t : Cost) (c : State) (h : FiniteInk c) (n : ℕ) :
    budget t c n ≤ width c n h.toFinset.card := by
  have hp := price_bounds t (word c n 12)
  have hs : (sites c n).card ≤ (sites c (n+12)).card := by
    apply Finset.card_le_card
    unfold sites
    apply Finset.image_mono
    exact Finset.range_mono (by omega)
  have hw : windowEvents c n ≤ 13 * ((h.toFinset.card : ℤ)+1) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 13, ((h.toFinset.card : ℤ)+1) := by
        apply Finset.sum_le_sum
        intro i _
        have hb : firstBlack c (n+i) ≤ h.toFinset.card := by
          apply Finset.card_le_card
          intro z hz
          exact h.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
        unfold events
        split <;> omega
      _ = _ := by simp [mul_add]
  unfold budget width gap
  omega

theorem width_nonneg {t : Cost} (ht : checks t = true) (c : State) (h : FiniteInk c) (n : ℕ) :
    0 ≤ width c n h.toFinset.card := by
  have he := budget_controls ht c n (false,false) 0 0 (by omega) (by omega)
  rw [sub_self] at he
  exact he.trans (budget_le t c h n)

/-- Span bound for either diagonal, with both orders of the endpoints. -/
theorem diagonal_span {t : Cost} (ht : checks t = true) (c : State) (h : FiniteInk c) (n : ℕ)
    (f : Normal) {p q : Point} (hp : p ∈ sites c n) (hq : q ∈ sites c n) :
    level f p - level f q ≤ width c n h.toFinset.card := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_range] at hi hj
  exact (budget_controls ht c n f i j (by omega) (by omega)).trans (budget_le t c h n)

end Langton.Discovery.Deficit
