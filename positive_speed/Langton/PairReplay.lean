import Langton.PairCriterion

/-! # Testing the proposed quadratic pair budget on a genuine run
A bitset replay, proved correct against the ordinary unbounded ant.
The replay starts on the left edge facing east. -/
namespace Langton.PairChronology.Replay
open BoardUpper

structure Packed where
  mask : ℕ
  pos : Point
  dir : Dir
  deriving DecidableEq

def address (p : Point) := p.1.toNat + 48*p.2.toNat

def valid (p : Point) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 < 48 ∧ 0 ≤ p.2 ∧ p.2 < 48)

theorem valid_iff (p : Point) : valid p = true ↔ InBoard 48 48 p := by simp [valid,InBoard]

def paint (m : ℕ) (p : Point) := valid p && m.testBit (address p)

def actual (z : Packed) : State := ⟨paint z.mask,z.pos,z.dir⟩

def color (z : Packed) := paint z.mask z.pos

def tick (z : Packed) : Packed :=
  let d := turn (color z) z.dir
  ⟨z.mask ^^^ (1 <<< address z.pos),z.pos + vec d,d⟩

theorem exact_step {z : Packed} (h : valid z.pos = true) :
    actual (tick z) = step (actual z) := by
  simp only [step,actual,tick,color,State.mk.injEq,true_and,and_true]
  funext p
  by_cases eq : p = z.pos
  · subst p
    simp [paint,h,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow]
  rw [if_neg eq]
  by_cases hp : valid p = true
  · have h1 := (valid_iff p).mp hp
    have h2 := (valid_iff z.pos).mp h
    have ne : address z.pos ≠ address p := by
      unfold address
      unfold InBoard at h1 h2
      intro he
      apply eq
      apply Prod.ext <;> omega
    simp [paint,hp,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,ne]
  · simp [paint,hp]

structure Data where
  z : Packed
  ok : Bool
  white : ℕ
  black : ℕ
  deriving DecidableEq

def inc (a b c : Bool) : ℕ := if a = c ∧ b = c then 1 else 0

def advance (r : Data) : Data :=
  let a := color r.z
  let b := color (tick (tick r.z))
  ⟨tick r.z, r.ok && valid r.z.pos && valid (tick r.z).pos,
    r.white + inc a b false,r.black + inc a b true⟩

def loop (z : Packed) (n : ℕ) : Data :=
  Nat.rec (motive:=fun _ => Data) ⟨z,true,0,0⟩ (fun _ r => advance r) n

def Correct (s : State) (n : ℕ) (r : Data) : Prop :=
  (∀ j < n, InBoard 48 48 (run s j).pos) ∧
    actual r.z = run s n ∧ r.white = twins s (n+2) false ∧ r.black = twins s (n+2) true

theorem correct (z : Packed) (n : ℕ) (h : (loop z n).ok = true) :
    Correct (actual z) n (loop z n) := by
  induction n with
  | zero => simp [Correct,twins,loop,run]
  | succ n ih =>
    let s := actual z
    let r := loop z n
    change (advance r).ok = true at h
    simp only [advance,Bool.and_eq_true] at h
    obtain ⟨stay,st,w,b⟩ := ih h.1.1
    change actual r.z = run s n at st
    have e : actual (tick r.z) = run s (n+1) := by rw [exact_step h.1.2,st,run]
    have f : actual (tick (tick r.z)) = run s (n+2) := by rw [exact_step h.2,e]; rfl
    have first : color r.z = read s n := by rw [read,← st]; rfl
    have last : color (tick (tick r.z)) = read s (n+2) := by rw [read,← f]; rfl
    have next (a : Bool) : twins s (n+1+2) a =
        twins s (n+2) a + inc (color r.z) (color (tick (tick r.z))) a := by
      simp only [twins,inc,first,last,Nat.add_sub_cancel,Finset.sum_range_succ (n:=n)]
    change Correct s (n+1) (advance r)
    refine ⟨?_,e,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · exact stay j hj
      · rw [← st]; exact (valid_iff _).mp h.1.2
    · rw [next]; exact congrArg (· + _) w
    · rw [next]; exact congrArg (· + _) b

def finalCheck (r : Data) (w b : ℕ) : Bool :=
  r.ok && valid r.z.pos && valid (tick r.z).pos && !valid (tick (tick r.z)).pos &&
    r.white == w && r.black == b

theorem result {z : Packed} {n w b : ℕ} (h : finalCheck (loop z n) w b = true) :
    FirstExit 48 48 (actual z) (n+2) ∧
    twins (actual z) (n+2) false = w ∧ twins (actual z) (n+2) true = b := by
  let r := loop z n
  change finalCheck r w b = true at h
  simp only [finalCheck,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,hw⟩,hb⟩ := h
  obtain ⟨stay,st,w',b'⟩ := correct z n h0
  change actual r.z = run (actual z) n at st
  have e : actual (tick r.z) = run (actual z) (n+1) := by rw [exact_step h1,st,run]
  have f : actual (tick (tick r.z)) = run (actual z) (n+2) := by
    rw [exact_step h2,e]; rfl
  refine ⟨firstExit_of_prefix ?_ ?_,w'.symm.trans hw,b'.symm.trans hb⟩
  · intro i hi
    rcases (show i < n ∨ i = n ∨ i = n+1 by omega) with h|rfl|rfl
    · exact stay i h
    · rw [← st]; exact (valid_iff _).mp h1
    · rw [← e]; exact (valid_iff _).mp h2
  · rw [← f, ← valid_iff]
    exact Bool.eq_false_iff.mp h3

end Langton.PairChronology.Replay
