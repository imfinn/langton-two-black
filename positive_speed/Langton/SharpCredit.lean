import Langton.ArmSharp
import Langton.SharpInterface

/-!
# From numerical checks on three synchronized tapes to a seam bound

The principal tape consists of complete rightward excursions. The other
two tapes are its shift and the child calls emitted one column farther
out. Their validity follows from shorter time intervals. A final check
either bounds the principal credit outright or charges at most `cap`
more than the child credit.
-/
namespace Langton.BoardUpper.Sharp

namespace DFA

variable (d : DFA)

theorem read_append (p : Bool) (a : ℕ) (v w : Word) :
    d.read p a (v ++ w) = d.read p (d.read p a v) w := by
  induction v generalizing a with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append,read,ih]

theorem total_append (p : Bool) (a : ℕ) (v w : Word) :
    d.total p a (v ++ w) = d.total p a v + d.total p (d.read p a v) w := by
  induction v generalizing a with
  | nil => simp [read,total]
  | cons i v ih => simp only [List.cons_append,total,read,ih,add_assoc]

/-- Continue reading the opposite tape. Its next letter combines the
previous principal return port and the next principal entry port. -/
def opposite (p : Bool) (b : ℕ) (y : Option Port) : Word → ℕ
  | [] => b
  | i :: w => d.read (!p) (d.bridge p b y i.1) (shift (i :: w))

theorem opposite_cons (p : Bool) (b : ℕ) (y : Option Port) (x z : Port) (w : Word) :
    d.opposite p b y ((x,z) :: w) = d.opposite p (d.bridge p b y x) (some z) w := by
  cases w <;> rfl

theorem opposite_none (p : Bool) (b : ℕ) (w : Word) :
    d.opposite p b none w = d.read (!p) b (shift w) := by
  cases w <;> rfl

def Credit (cap cutoff : ℤ) (p : Bool) (n : ℕ) (w : Word) : Prop :=
  d.valid p (d.read p 1 w) ∧
    d.total p 1 w + d.H p (d.read p 1 w) ≤ cutoff + cap * (n : ℤ)

end DFA

namespace Checked

variable {d : DFA} {P : Product} {unit cap slack cutoff : ℤ}
  (hc : Checked d P unit cap slack cutoff)

include hc

theorem valid_before {p : Bool} {s : ℕ} {w : Word}
    (endValid : d.valid p (d.read p s w)) : d.valid p s := by
  induction w generalizing s with
  | nil => exact endValid
  | cons i w ih =>
    have h := ih (s := d.step p s i) endValid
    by_contra hn
    rw [hc.dead _ _ _ hn] at h
    exact (Nat.lt_irrefl 0) h.1

theorem gain_word {p : Bool} {s : ℕ} {w : Word}
    (endValid : d.valid p (d.read p s w)) :
    d.L p s + unit * (w.length : ℤ) ≤ d.L p (d.read p s w) + d.total p s w := by
  induction w generalizing s with
  | nil => simp [DFA.read,DFA.total]
  | cons i w ih =>
    have init := hc.valid_before endValid
    have rest := ih (s := d.step p s i) endValid
    rw [DFA.read] at endValid
    have here := hc.gain p s i init (hc.valid_before endValid)
    rw [DFA.read,DFA.total,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    omega

/-- In the product invariant X is the difference of the first and
third tape totals, Y the first tape total. -/
theorem follow {p : Bool} {m n : Mask} {w v : Word} (f : Feed p m w n v)
    {y : Option Port} {a b c : ℕ} {X Y : ℤ} (start : P p m y a b c X Y)
    (ha : d.valid p a) (hb : d.valid (!p) (d.opposite p b y w))
    (hv : d.valid (!p) (d.read (!p) c v)) :
    d.valid p (d.read p a w) ∧
    ∃ z, P p n z (d.read p a w) (d.opposite p b y w) (d.read (!p) c v)
      (X + d.total p a w - d.total (!p) c v) (Y + d.total p a w) := by
  induction f generalizing y a b c X Y with
  | nil => exact ⟨ha,y,by simpa [DFA.total,DFA.read,DFA.opposite] using start⟩
  | @cons m x z n v w k u hstep _ ih =>
    rw [DFA.read_append] at hv
    have validB : d.valid (!p) (d.bridge p b y x) :=
      hc.valid_before (w := shift ((x,z) :: w)) hb
    obtain ⟨hA,hnext⟩ := hc.advance _ _ _ _ _ _ _ _ _ _ _ _ start hstep validB
      (hc.valid_before hv)
    rw [DFA.opposite_cons] at hb
    obtain ⟨endOK,last,lastP⟩ := ih hnext hA hb hv
    refine ⟨endOK,last,?_⟩
    rw [DFA.read,DFA.opposite_cons,DFA.read_append,DFA.total,DFA.total_append]
    convert lastP using 1 <;> ring

theorem row_rule (hcap : 0 ≤ cap) (hcut : 0 ≤ cutoff) :
    Rule (d.Credit cap cutoff) := by
  constructor
  · intro p n
    refine ⟨(hc.start p).1,?_⟩
    have := (hc.start p).2.2
    have := mul_nonneg hcap (Int.natCast_nonneg n)
    simp only [DFA.total,DFA.read]
    omega
  · intro p n k m m' x z w v f child rev
    obtain ⟨hc',cv⟩ := child
    have hb : d.valid (!p) (d.opposite p 1 none ((x,z)::w)) := by
      rw [DFA.opposite_none]; exact rev.1
    obtain ⟨ha,t,hprod⟩ := hc.follow f (hc.seed p m) (hc.start p).1 hb hc'
    refine ⟨ha,?_⟩
    have fin := hc.finish _ _ _ _ _ _ _ _ hprod
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have := mul_nonneg hcap (Int.natCast_nonneg n)
    omega

theorem bound {p : Bool} {n : ℕ} {w : Word} (h : d.Credit cap cutoff p n w) :
    unit * (w.length : ℤ) ≤ cap * (n : ℤ) + (slack + cutoff) := by
  obtain ⟨ha,hb⟩ := h
  have := (hc.start p).2.1
  have := hc.cover _ _ ha
  have := hc.gain_word ha
  omega

theorem seam (hu : 0 < unit) (hcap : 0 ≤ cap) (hcut : 0 ≤ cutoff)
    {N q : ℕ} (r : Track N q) (z : ℤ) (w : ℕ) (hz : z + (w : ℤ) = (N : ℤ)) :
    unit * (tally r.x z q : ℤ) ≤ 2 * cap * (w : ℤ) + 2*(slack+cutoff) + 2*unit := by
  obtain ⟨u,hp,ht⟩ := seam_witness (hc.row_rule hcap hcut) r z w hz
  have bound := hc.bound hp
  have le : (tally r.x z q : ℤ) ≤ 2 * (u.length : ℤ) + 2 := by exact_mod_cast ht
  have le' := mul_le_mul_of_nonneg_left le hu.le
  rw [mul_add,mul_left_comm unit 2,mul_comm unit 2] at le'
  rw [mul_assoc 2 cap]
  omega

end Checked
end Langton.BoardUpper.Sharp
