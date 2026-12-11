import Langton.DiagonalTable
import Langton.DiagonalPaint

/-!
# Applying a diagonal certificate along a run

The table always has a one-letter row for the current sign. At a
backward step, the edge for the preceding sign cannot be marked illegal
because every prefix of a run satisfies the first-return test. Its
destination row therefore gives another actual prefix and the price
inequality for that step.
-/

namespace Langton.Diagonal.Table

variable {d : Table} {a b : ℤ}

def Seen (d : Table) (a b : ℤ) (s : State) (i : ℕ) : Prop :=
  i < d.size ∧ letters a b s (d.get i).word.length = (d.get i).word

theorem begin_run (h : d.Valid) (a b : ℤ) (s : State) :
    ∃ i, d.Seen a b s i := by
  have hdr := h.1
  simp only [header, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdr
  obtain ⟨⟨⟨_,_,_,_,hi⟩,down⟩,above⟩ := hdr
  cases e : up a b s.dir with
  | false =>
    refine ⟨0, by omega, ?_⟩
    simp [down, letters, e]
  | true =>
    refine ⟨1, hi, ?_⟩
    simp [above, letters, e]

private lemma take_letters (a b : ℤ) (s : State) (n m : ℕ) :
    (letters a b s n).take m = letters a b s (min n m) := by
  induction n generalizing s m with
  | zero => simp [letters]
  | succ n ih =>
    cases m with
    | zero => simp [letters]
    | succ m =>
      rw [Nat.succ_min_succ, letters, letters, List.take_succ_cons, ih]

private lemma read_edge (h : d.Valid) (s : State) {j : ℕ}
    (hj : d.Seen a b (step s) j) :
    ∃ hint, d.edge (d.get j).word
      (d.get j).cost (up a b s.dir) (up a b (step s).dir) hint = true := by
  have ok := h.2 j hj.1
  have eq := hj.2
  cases e : (d.get j).word with
  | nil => simp [check,e] at ok
  | cons v t =>
    simp only [check, e, Bool.and_eq_true] at ok
    rw [e, List.length_cons, letters, List.cons.injEq] at eq
    rw [eq.1]
    cases up a b s.dir
    · exact ⟨_,ok.1.2⟩
    · exact ⟨_,ok.2⟩

theorem prepend (h : d.Valid) (hs : Sign a b) (s : State) {j : ℕ}
    (hj : d.Seen a b (step s) j) :
    ∃ i, d.Seen a b s i ∧
      d.Price (up a b s.dir) (up a b (step s).dir) (d.get i).cost (d.get j).cost := by
  obtain ⟨hint,ok⟩ := read_edge h s hj
  have letr : letters a b s ((d.get j).word.length + 1) =
      up a b s.dir :: (d.get j).word := by rw [letters, hj.2]
  simp only [edge, ← letr, take_letters] at ok
  split at ok
  · rw [letters_legal hs] at ok
    contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨hi,pref⟩,price⟩ := ok
    have len (s : State) (k : ℕ) : (letters a b s k).length = k := by
      induction k generalizing s <;> simp [letters, *]
    have hm := congrArg List.length pref
    rw [len] at hm
    rw [hm] at pref
    exact ⟨_,⟨hi,pref⟩,price⟩

end Langton.Diagonal.Table
