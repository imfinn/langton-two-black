import Langton.DiscoveryTrace

namespace Langton.Discovery

/-- Exactly the positions read in the first n updates; the final landing
counts only if it was already among those reads. -/
def sites (c : State) (n : ℕ) : Finset Point :=
  (Finset.range n).image (head c)

def firstWhite (c : State) (n : ℕ) : ℕ :=
  ((sites c n).filter (fun p => c.board p = false)).card

def firstBlack (c : State) (n : ℕ) : ℕ :=
  ((sites c n).filter (fun p => c.board p = true)).card

theorem firstColors (c : State) (n : ℕ) :
    firstWhite c n + firstBlack c n = (sites c n).card := by
  simpa [firstWhite, firstBlack] using
    (Finset.filter_card_add_filter_neg_card_eq_card (s := sites c n) (fun p => c.board p = false))

theorem first_iff_not_mem (c : State) (n : ℕ) :
    (label c n).1 = .first ↔ head c n ∉ sites c n := by
  simp [fresh_iff, sites]

def balance (c : State) (n : ℕ) : ℤ := (firstWhite c n : ℤ) - firstBlack c n

theorem balance_succ (c : State) (n : ℕ) :
    balance c (n+1) = balance c n + signed (label c n) := by
  have hi : sites c (n+1) = insert (head c n) (sites c n) := by
    simp [sites, Finset.range_add_one]
  by_cases hh : head c n ∈ sites c n
  · have hnofirst : (label c n).1 ≠ .first := by simpa [first_iff_not_mem] using hh
    rw [Finset.insert_eq_of_mem hh] at hi
    simp [balance, firstWhite, firstBlack, hi, signed, hnofirst]
  · have hf := (first_iff_not_mem c n).mpr hh
    have hcolor : (label c n).2 = c.board (head c n) :=
      board_untouched (a := 0) (b := n) (p := head c n) (Nat.zero_le _)
        (fun k _ hk => fresh_iff.mp hf k hk)
    have hc (b : Bool) : head c n ∉ (sites c n).filter (fun p => c.board p = b) := by
      simp [hh]
    cases he : c.board (head c n) <;>
      simp [balance, firstWhite, firstBlack, hi, signed, hf, hcolor, he,
        Finset.filter_insert, Finset.card_insert_of_not_mem (hc false),
        Finset.card_insert_of_not_mem (hc true)] <;> omega

def history (c : State) (n : ℕ) : Context :=
  ((List.range n).any (fun i => (label c i).1 == .rootReturn),
   ((List.range n).map (label c)).drop (n-9))

theorem history_succ (c : State) (n : ℕ) :
    history c (n+1) = advance (history c n) (label c n) := by
  simp only [history, advance, List.range_succ, List.map_append, List.map_singleton,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false, Prod.mk.injEq, true_and]
  have he : n - 9 ≤ ((List.range n).map (label c)).length := by simp
  rw [← List.drop_append_of_le_length he, List.drop_drop, List.length_drop, List.length_map,
    List.length_range, show n - 9 + (n - (n-9) + 1 - 9) = n + 1 - 9 by omega]

theorem admitted (c : State) (n : ℕ) :
    admits (history c n) (label c n) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · by_cases h : (label c n).1 = .rootReturn
    · have hh : (history c n).1 = false := by
        apply List.any_eq_false.mpr
        intro i hi
        exact fun e => root_unique h (List.mem_range.mp hi) (beq_iff_eq.mp e)
      simp [hh]
    · simp [h]
  · let s := n - 9
    let k := n - s
    have he : s+k = n := by dsimp [s, k]; omega
    have hw : (history c n).2 = word c s k := by
      change ((List.range n).map (label c)).drop s = _
      conv_lhs => arg 2; rw [← he]
      simp [word, List.range_add, List.range'_eq_map_range, List.map_append]
    have ha : word c s k ++ [label c n] = word c s (k+1) := by
      simp [word, List.range'_concat, he]
    rw [hw, ha]
    apply allowed_word
    simp [word]
    dsimp [s, k]
    omega

private theorem letter_mem (a : Label) : a ∈ alphabet := by
  rcases a with ⟨m, b⟩
  cases m <;> cases b <;> simp [alphabet]

private theorem score_bounds {t : Table} (ht : verifies t = true) (c : State) (n : ℕ) :
    ∃ p, t[history c n]? = some p ∧
       2 * balance c n - n ≤ p.1 ∧ -2 * balance c n - n ≤ p.2 := by
  obtain ⟨h0, hstep⟩ := Bool.and_eq_true_iff.mp ht
  induction n with
  | zero =>
    refine ⟨(0, 0), beq_iff_eq.mp h0, ?_⟩
    simp [balance, firstWhite, firstBlack, sites]
  | succ n ih =>
    obtain ⟨p, hp, h₁, h₂⟩ := ih
    have hctx := List.all_eq_true.mp hstep (history c n, p)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp)
    have hnext := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hctx).2
      (label c n) (letter_mem _)
    simp only [admitted, Bool.not_true, Bool.false_or, ← history_succ] at hnext
    cases hq : t[history c (n+1)]? with
    | none => simp [hq] at hnext
    | some q =>
      refine ⟨q, rfl, ?_⟩
      simp [hq, score] at hnext
      rw [balance_succ]
      omega

/-- Soundness for any finite table satisfying the two checked inequalities. -/
theorem imbalance_of_verifies {t : Table} (ht : verifies t = true) (c : State) (n : ℕ) :
    2 * |(firstWhite c n : ℤ) - firstBlack c n| ≤ (n : ℤ) + 7 := by
  obtain ⟨p, hp, h₁, h₂⟩ := score_bounds ht c n
  have hctx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 (history c n, p)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp)
  have hmax : p.1 ≤ 7 ∧ p.2 ≤ 7 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hctx).1
  change 2 * |balance c n| ≤ _
  rcases le_total 0 (balance c n) with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

end Langton.Discovery
