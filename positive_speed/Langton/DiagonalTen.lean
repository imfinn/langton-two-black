import Langton.DiagonalCenter
import Langton.PairReplay

/-!
# Coefficient one fails for both diagonal questions

The 10 by 10 example simultaneously exceeds the area on both projections.
The 12 by 12 example exceeds the area on the central line x = y itself.
The checker reuses the verified 48-column simulator, with all cells outside
the smaller board cropped to white. Both certificates use kernel reduction.
-/
namespace Langton.DiagonalVisits
open PairChronology.Replay
section
variable (N : ℕ) (jp jm : ℤ) (p m : ℕ)

private def inside (p : Point) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N)

private theorem inside_iff (p : Point) : inside N p = true ↔ InBoard N N p := by
  simp [inside,InBoard]

private def crop (s : State) : State := ⟨fun p => inside N p && s.board p,s.pos,s.dir⟩

private theorem crop_step (s : State) (h : inside N s.pos = true) :
    crop N (step s) = step (crop N s) := by
  simp only [step,crop,h,Bool.true_and,State.mk.injEq,and_true]
  funext p
  by_cases hp : p = s.pos
  · subst p; simp [h]
  · simp [hp]

private theorem tick_step (hN : N ≤ 48) (a : Packed) (h : inside N a.pos = true) :
    crop N (actual (tick a)) = step (crop N (actual a)) := by
  have ha : valid a.pos = true := by
    rw [valid_iff]
    rw [inside_iff] at h
    unfold InBoard at *
    omega
  rw [exact_step ha,crop_step N (actual a) h]

private structure Trace where
  ant : Packed
  ok : Bool
  plus : ℕ
  minus : ℕ

private def count (r : Trace) : Trace :=
  ⟨tick r.ant, r.ok && inside N r.ant.pos,
    r.plus + if Reversal.z N 1 r.ant.pos = jp then 1 else 0,
    r.minus + if Reversal.z N (-1) r.ant.pos = jm then 1 else 0⟩

private def replay (a : Packed) (n : ℕ) :=
  Nat.rec (motive := fun _ => Trace) ⟨a,true,0,0⟩ (fun _ r => count N jp jm r) n

private theorem sound (hN : N ≤ 48) (a : Packed) (n : ℕ) (h : (replay N jp jm a n).ok = true) :
    (∀ i < n, InBoard N N (run (crop N (actual a)) i).pos) ∧
    crop N (actual (replay N jp jm a n).ant) = run (crop N (actual a)) n ∧
    (replay N jp jm a n).plus = visits N 1 (crop N (actual a)) n jp ∧
    (replay N jp jm a n).minus = visits N (-1) (crop N (actual a)) n jm := by
  induction n with
  | zero => simp [run,visits,replay]
  | succ n ih =>
    change (count N jp jm (replay N jp jm a n)).ok = true at h
    simp only [count,Bool.and_eq_true] at h
    obtain ⟨stay,st,plus,minus⟩ := ih h.1
    have pos : (replay N jp jm a n).ant.pos = (run (crop N (actual a)) n).pos := congrArg State.pos st
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact stay i hi
      · rw [← pos]; exact (inside_iff N _).mp h.2
    · change crop N (actual (tick (replay N jp jm a n).ant)) = _
      rw [tick_step N hN _ h.2,st,run]
    · change (count N jp jm (replay N jp jm a n)).plus = _
      rw [count,plus,pos,visits,visits,Finset.sum_range_succ]
    · change (count N jp jm (replay N jp jm a n)).minus = _
      rw [count,minus,pos,visits,visits,Finset.sum_range_succ]

private def check (r : Trace) : Bool :=
  r.ok && inside N r.ant.pos && !inside N (tick r.ant).pos && r.plus == p && r.minus == m

private theorem verified (hN : N ≤ 48) (a : Packed) (n : ℕ) (h : check N p m (replay N jp jm a n) = true) :
    FirstExit N N (crop N (actual a)) (n+1) ∧
    visits N 1 (crop N (actual a)) n jp = p ∧
    visits N (-1) (crop N (actual a)) n jm = m := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ok,hin⟩,hout⟩,p⟩,m⟩ := h
  obtain ⟨stay,st,v,w⟩ := sound N jp jm hN a n ok
  refine ⟨firstExit_of_prefix ?_ ?_,v.symm.trans p,w.symm.trans m⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact stay i hi
    · rw [← st]; exact (inside_iff N _).mp hin
  · rw [run,← st,← tick_step N hN _ hin,← inside_iff]
    exact Bool.eq_false_iff.mp hout

end

namespace Ten
/-- Bottom row first. Bit zero (the rightmost digit) corresponds to column zero. -/
private def initial : Packed :=
  let rows : List ℕ := [0b0111100100, 0b1110000000, 0b0111001011, 0b0011001001, 0b0101001101,
    0b0010010000, 0b0011011000, 0b0101110110, 0b1010011011, 0b0100101100]
  ⟨rows.foldr (fun row m => row ||| (m <<< 48)) 0, (0,8), .east⟩

def seed := crop 10 (actual initial)

theorem starts : StartsIn 10 10 seed := by
  refine ⟨by apply (inside_iff 10 _).mp; decide, ?_⟩
  intro z h
  change (inside 10 z && _) = true at h
  exact (inside_iff 10 z).mp (Bool.and_eq_true_iff.mp h).1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem replay_ok : check 10 101 104 (replay 10 1 (-1) initial 593) = true := by decide +kernel

theorem record :
    FirstExit 10 10 seed 594 ∧
    visits 10 1 seed 593 1 = 101 ∧ visits 10 (-1) seed 593 (-1) = 104 :=
  verified 10 1 (-1) 101 104 (by decide) initial 593 replay_ok

end Ten

theorem not_peak_one : ¬ Peak 1 := by
  intro h
  obtain ⟨ht,p,m⟩ := Ten.record
  obtain ⟨b,hb,bound⟩ := h 10 Ten.seed 594 Ten.starts ht
  rcases hb.2 with rfl | rfl
  · specialize bound 1
    change visits 10 1 Ten.seed 593 1 ≤ 100 at bound
    omega
  · specialize bound (-1)
    change visits 10 (-1) Ten.seed 593 (-1) ≤ 100 at bound
    omega


namespace Twelve
private def initial : Packed :=
  let rows : List ℕ := [0b011000100000, 0b001111101001, 0b110001011000, 0b101001110101,
    0b010011000001, 0b010110100110, 0b010001110010, 0b001010101010,
    0b111000000000, 0b111011010010, 0b111111000001, 0b010000100000]
  ⟨rows.foldr (fun row m => row ||| (m <<< 48)) 0, (0,2), .east⟩

def seed := crop 12 (actual initial)

theorem starts : StartsIn 12 12 seed := by
  refine ⟨by apply (inside_iff 12 _).mp; decide, ?_⟩
  intro z h
  change (inside 12 z && _) = true at h
  exact (inside_iff 12 z).mp (Bool.and_eq_true_iff.mp h).1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem replay_ok : check 12 85 155 (replay 12 (2) 0 initial 898) = true := by decide +kernel

theorem record : FirstExit 12 12 seed 899 ∧ visits 12 1 seed 898 (2) = 85 ∧
    visits 12 (-1) seed 898 0 = 155 :=
  verified 12 (2) 0 85 155 (by decide) initial 898 replay_ok

end Twelve

theorem not_center_one : ¬ Center 1 := by
  intro h
  have bound := h 12 Twelve.seed 899 Twelve.starts Twelve.record.1
  change visits 12 (-1) Twelve.seed 898 0 ≤ 144 at bound
  rw [Twelve.record.2.2] at bound
  omega

end Langton.DiagonalVisits
