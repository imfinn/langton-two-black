import Langton.Core

/-!
A finite turn word is realizable exactly when the prescribed path never
asks for an inconsistent reread.  This is a decision procedure for arbitrary
word lengths, including a construction of a finite starting board.
-/

namespace Langton.Markers

/-- Consecutive letters of a stream. In an ant stream true means black/left. -/
def window (f : ℕ → Bool) (t : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => f t :: window f (t+1) n

@[simp] theorem window_length (f : ℕ → Bool) (t n : ℕ) : (window f t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [window, ih]

theorem window_add (f : ℕ → Bool) (t m n : ℕ) :
    window f t (m+n) = window f t m ++ window f (t+m) n := by
  induction m generalizing t with
  | zero => simp [window]
  | succ m ih =>
    rw [Nat.succ_add, window, window, ih, List.cons_append, show t+1+m=t+(m+1) by omega]

theorem window_shift (s : State) (t n : ℕ) :
    window (read s) t n = window (read (run s t)) 0 n := by
  have aux (u : ℕ) (k : ℕ) : window (read s) (t+u) k = window (read (run s t)) u k := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih => simp only [window, read, run_add s t u, Nat.add_assoc, ih]
  exact aux 0 n

private abbrev Needs := List (Point × Bool)

/-- Reconstruct the required initial reads backwards. An earlier visit
supersedes a later one in the association list, and must alternate with it. -/
private def requirements (p : Point) (d : Dir) : List Bool → Option Needs
  | [] => some []
  | b :: w =>
    let d' := turn b d
    match requirements (p + vec d') d' w with
    | none => none
    | some r => if r.lookup p == some b then none else some ((p,b) :: r)

private def Fits (board : Point → Bool) (z : Point) (r : Needs) : Prop :=
  ∀ q c, r.lookup q = some c → board (z + q) = c

private lemma prepend_iff (board : Point → Bool) (z p : Point) (b : Bool) (r : Needs) :
    (board (z+p) = b ∧ Fits (fun q => if q = z+p then !(board (z+p)) else board q) z r) ↔
    (r.lookup p ≠ some b ∧ Fits board z ((p,b) :: r)) := by
  constructor
  · rintro ⟨h, htail⟩
    constructor
    · intro heq
      have hf := htail p b heq
      simp [h] at hf
    · intro q c hc
      by_cases he : q = p
      · subst q
        simp [List.lookup_cons] at hc
        exact h.trans hc
      · have hne : (q == p) = false := by simpa using he
        simp [List.lookup_cons, hne] at hc
        simpa [he] using htail q c hc
  · rintro ⟨hne, hall⟩
    have hp := hall p b (by simp [List.lookup_cons])
    refine ⟨hp, ?_⟩
    intro q c hc
    by_cases he : q = p
    · subst q
      have ne : c ≠ b := by intro e; exact hne (e ▸ hc)
      simp only [if_pos rfl, hp]
      cases c <;> cases b <;> simp_all
    · have hb : (q == p) = false := by simpa using he
      have hq := hall q c (by simp [List.lookup_cons, hb, hc])
      simpa [he] using hq

private theorem requirements_spec (w : List Bool) (p z : Point) (d : Dir)
    (board : Point → Bool) :
    window (read ⟨board, z+p, d⟩) 0 w.length = w ↔
      ∃ r, requirements p d w = some r ∧ Fits board z r := by
  induction w generalizing p d board with
  | nil => simp [window, requirements, Fits]
  | cons b w ih =>
    rw [List.length_cons, window, List.cons.injEq, window_shift _ (0+1)]
    change (board (z+p) = b ∧ window (read (step ⟨board,z+p,d⟩)) 0 w.length = w) ↔ _
    let d' := turn b d
    let p' := p + vec d'
    let after := fun q => if q = z+p then !(board (z+p)) else board q
    have hs (h : board (z+p) = b) :
        step ⟨board,z+p,d⟩ = ⟨after,z+p',d'⟩ := by
      simp [step, after, p', d', h, add_assoc]
      funext q
      by_cases he : q = z+p <;> simp [he, h]
    have htail : (board (z+p) = b ∧ window (read (step ⟨board,z+p,d⟩)) 0 w.length = w) ↔
        (board (z+p) = b ∧ ∃ r, requirements p' d' w = some r ∧ Fits after z r) := by
      apply and_congr_right
      intro h
      rw [hs h, ih]
    rw [htail]
    simp only [requirements]
    cases hr : requirements p' d' w with
    | none => simp [show requirements (p+vec (turn b d)) (turn b d) w = none from hr]
    | some r =>
      have hr' : requirements (p+vec (turn b d)) (turn b d) w = some r := hr
      simp only [hr', Option.some.injEq, exists_eq_left']
      rw [prepend_iff]
      by_cases hc : r.lookup p = some b <;> simp [hc]

/-- Boolean realizability test. The offset is free and the four starting
headings are all allowed. -/
def physical (w : List Bool) : Bool :=
  [Dir.north, .east, .south, .west].any fun d => (requirements 0 d w).isSome

theorem physical_of_read (s : State) (t n : ℕ) :
    physical (window (read s) t n) = true := by
  rw [window_shift]
  generalize run s t = a
  obtain ⟨board, z, d⟩ := a
  apply List.any_eq_true.mpr
  refine ⟨d, by cases d <;> simp, ?_⟩
  obtain ⟨r, hr, _⟩ := (requirements_spec (window (read ⟨board,z,d⟩) 0 n) 0 z d board).mp
    (by rw [add_zero, window_length])
  simp [hr]

theorem physical_iff (w : List Bool) :
    physical w = true ↔ ∃ s : State, FiniteInk s ∧ window (read s) 0 w.length = w := by
  constructor
  · intro h
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hd
    let board := fun q => (r.lookup q).getD false
    refine ⟨⟨board,0+0,d⟩, ?_, (requirements_spec w 0 0 d board).mpr ⟨r, hr, ?_⟩⟩
    · apply (List.finite_toSet (r.map Prod.fst)).subset
      intro q hq
      change (r.lookup q).getD false = true at hq
      have hlook : r.lookup q = some true := by
        cases hq' : r.lookup q <;> simp_all
      obtain ⟨l, m, eq, _⟩ := List.lookup_eq_some_iff.mp hlook
      simp [eq]
    · intro q c hc
      simp [board, hc]
  · rintro ⟨s, _, hs⟩
    exact hs ▸ physical_of_read s 0 w.length

end Langton.Markers
