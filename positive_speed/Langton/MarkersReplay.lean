import Langton.MarkersTail
import Langton.MarkersBitset

/-!
A finite certificate for a lifetime count on one specified board. The
prefix is replayed from its initial ink, the final board must pass the
infinite-tail test, and the first nine tail letters complete the last
nine prefix windows. Distinct starts count even when their windows overlap.
-/

namespace Langton.Markers

/-- The complete set of exceptional times is finite and has exactly this size. -/
def ExactlyDefects (s : State) (count : ℕ) : Prop :=
  ∃ times : Finset ℕ, times.card = count ∧
    ∀ i, i ∈ times ↔ legal (window (read s) i 10) = false

namespace Records

open Wave Census

def seed (marks : List Point) : State :=
  ⟨fun p => decide (p ∈ marks), 0, .north⟩

def initial : List Point → Table
  | [] => ∅
  | p :: marks => (initial marks).insert p true

def start : Head := ⟨0, .north, none⟩

theorem start_eq (marks : List Point) : start.state (paint (initial marks)) = seed marks := by
  have hb (p : Point) : paint (initial marks) p = decide (p ∈ marks) := by
    induction marks with
    | nil => simp [paint, initial]
    | cons q marks ih =>
      by_cases he : q = p
      · subst q
        simp [paint, initial]
      · simpa [initial, paint, Std.HashMap.getElem?_insert, he, Ne.symm he] using ih
  exact congrArg (fun b => State.mk b 0 .north) (funext hb)

def replayPrefix : ℕ → Table → Head → List Bool → Table × Head × List Bool
  | 0, t, h, acc => (t,h,acc)
  | k+1, t, h, acc =>
    let b := paint t h.pos
    replayPrefix k (flipAt t h.pos) (h.move b) (b :: acc)

theorem replay_sound {k t h acc u g w} (he : replayPrefix k t h acc = (u,g,w)) :
    g.state (paint u) = run (h.state (paint t)) k ∧
      w = (window (read (h.state (paint t))) 0 k).reverse ++ acc := by
  induction k generalizing t h acc with
  | zero =>
    simp [replayPrefix] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp [run, window]
  | succ k ih =>
    rw [replayPrefix] at he
    obtain ⟨hend, hw⟩ := ih he
    rw [paint_flip, move_state] at hend hw
    constructor
    · rw [Nat.add_comm k, run_add]
      exact hend
    · rw [window, window_shift _ (0+1), List.reverse_cons, List.append_assoc, hw]
      rfl

def scan : ℕ → List Bool → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, w, acc =>
    let good := standardFlags.testBit (code (w.take 10))
    scan k w.tail (if good then acc else acc+1)

def badStarts (f : ℕ → Bool) (t n : ℕ) :=
  (List.range' t n).filter fun i => !legal (window f i 10)

theorem scan_sound (f : ℕ → Bool) (t n acc : ℕ) :
    scan n (window f t (n+9)) acc = acc + (badStarts f t n).length := by
  induction n generalizing t acc with
  | zero => simp [scan, badStarts]
  | succ n ih =>
    have take : (window f t (n+1+9)).take 10 = window f t 10 := by
      rw [show n+1+9 = 10+n by omega, window_add, List.take_left' (window_length ..)]
    have tail : (window f t (n+1+9)).tail = window f (t+1) (n+9) := by
      rw [show n+1+9 = n+9+1 by omega, window, List.tail_cons]
    rw [scan, take, tail, ← legal_bit, ih]
    simp only [badStarts, List.range'_succ, List.filter_cons]
    cases legal (window f t 10) <;> simp
    omega

def verify (marks : List Point) (n count : ℕ) (a : Tail) : Bool :=
  let (u,g,w) := replayPrefix n (initial marks) start []
  a.check u g && (scan n (w.reverse ++ window standardBit a.phase 9) 0 == count)

theorem verify_sound {marks n count a} (hc : verify marks n count a) :
    ExactlyDefects (seed marks) count ∧
      ∀ i, read (seed marks) (n+i) = standardBit (a.phase+i) := by
  unfold verify at hc
  generalize hr : replayPrefix n (initial marks) start [] = out at hc
  obtain ⟨u, g, w⟩ := out
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hend, hw⟩ := replay_sound hr
  rw [start_eq] at hend hw
  have fut (i : ℕ) : read (seed marks) (n+i) = standardBit (a.phase+i) := by
    unfold read
    rw [run_add, ← hend]
    exact Tail.sound hc.1 i
  refine ⟨?_, fut⟩
  have tail : window standardBit a.phase 9 = window (read (seed marks)) n 9 :=
    window_congr (fun i _ => (fut i).symm)
  have hcount := hc.2
  have join := window_add (read (seed marks)) 0 n 9
  rw [zero_add] at join
  rw [hw, List.append_nil, List.reverse_reverse, tail, ← join, scan_sound, zero_add] at hcount
  have nd : (badStarts (read (seed marks)) 0 n).Nodup := (List.nodup_range' 1).filter _
  refine ⟨(badStarts (read (seed marks)) 0 n).toFinset,
    (List.toFinset_card_of_nodup nd).trans hcount, ?_⟩
  intro i
  simp only [List.mem_toFinset, badStarts, List.mem_filter, List.mem_range'_1,
    zero_add, Nat.zero_le, true_and, Bool.not_eq_true']
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  by_contra! hlate
  have hl : legal (window (read (seed marks)) i 10) = true := by
    apply (legal_iff _).mpr
    refine ⟨(a.phase + (i-n)) % 104, by omega, window_congr ?_⟩
    intro j _
    rw [show i+j = n+(i-n+j) by omega, fut, ← Nat.add_assoc]
    simp only [standardBit, Nat.mod_add_mod]
  rw [hl] at hi
  contradiction

end Records

end Langton.Markers
