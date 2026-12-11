import Langton.Core

/-!
A local certificate for the universal five-row exit bound.

Each step of this automaton consists of two ordinary ant moves. The positions
on entry and on return lie at ports 0 through 4. An advance to the next
column may receive any reply of the opposite parity. The table `owed`
gives the remaining lower bound on the sum of the child weights and the
final column potential, given a return from the child. Each table entry
is checked locally by the kernel. No assumption of termination is needed.
-/

namespace Langton.BoardUpper

inductive Port where
  | a | b | c | d | e
  deriving DecidableEq

open Port

def index : Port → ℤ
  | a => 0 | b => 1 | c => 2 | d => 3 | e => 4

def oddPort : Port → Bool
  | a | c | e => false
  | b | d => true

theorem oddPort_eq (y : Port) : oddPort y = decide (index y % 2 = 1) := by
  cases y <;> decide

abbrev Mask := Port → Bool

def pack (v₀ v₁ v₂ v₃ v₄ : Bool) : Mask
  | a => v₀ | b => v₁ | c => v₂ | d => v₃ | e => v₄

def toggle (m : Mask) (y z : Port) : Mask :=
  fun u => if u = y ∨ u = z then !(m u) else m u

def dy (m : Mask) (y : Port) (fwd : Bool) : Bool := fwd != m y

def dep (m : Mask) (y z : Port) (fwd : Bool) : Bool := dy m y fwd == m z

def adjacent (m : Mask) (y z : Port) (fwd : Bool) : Prop :=
  index z = index y + (if dy m y fwd then 1 else -1)

def weight (y z : Port) : ℕ :=
  if (index y - index z).natAbs = 1 then 1 else 5

theorem weight_pos (y z : Port) : 1 ≤ weight y z := by
  unfold weight
  split <;> omega

/-- The five-bit mask potential, one row for each checker parity. -/
def potential (odd : Bool) (m : Mask) : ℕ :=
  match m a, m b, m c, m d, m e with
  | false, false, false, false, false => if odd then 3 else 3
  | true, false, false, false, false => if odd then 1 else 5
  | false, true, false, false, false => if odd then 3 else 1
  | true, true, false, false, false => if odd then 2 else 4
  | false, false, true, false, false => if odd then 3 else 3
  | true, false, true, false, false => if odd then 0 else 4
  | false, true, true, false, false => if odd then 4 else 2
  | true, true, true, false, false => if odd then 2 else 4
  | false, false, false, true, false => if odd then 1 else 3
  | true, false, false, true, false => if odd then 0 else 6
  | false, true, false, true, false => if odd then 2 else 2
  | true, true, false, true, false => if odd then 0 else 4
  | false, false, true, true, false => if odd then 2 else 4
  | true, false, true, true, false => if odd then 0 else 6
  | false, true, true, true, false => if odd then 2 else 2
  | true, true, true, true, false => if odd then 1 else 5
  | false, false, false, false, true => if odd then 5 else 1
  | true, false, false, false, true => if odd then 2 else 2
  | false, true, false, false, true => if odd then 6 else 0
  | true, true, false, false, true => if odd then 4 else 2
  | false, false, true, false, true => if odd then 4 else 0
  | true, false, true, false, true => if odd then 2 else 2
  | false, true, true, false, true => if odd then 6 else 0
  | true, true, true, false, true => if odd then 3 else 1
  | false, false, false, true, true => if odd then 4 else 2
  | true, false, false, true, true => if odd then 2 else 4
  | false, true, false, true, true => if odd then 4 else 0
  | true, true, false, true, true => if odd then 3 else 3
  | false, false, true, true, true => if odd then 4 else 2
  | true, false, true, true, true => if odd then 1 else 3
  | false, true, true, true, true => if odd then 5 else 1
  | true, true, true, true, true => if odd then 3 else 3

/-- Continuation prices. For each mask the entries are ordered by the
current port, then by the target port of opposite parity. Values for the
other parity play no role. -/
private def priceRow (ab ad ba bc be cb cd da dc de eb ed : ℕ) : Port → Port → ℕ
  | a, b => ab | a, d => ad
  | b, a => ba | b, c => bc | b, e => be
  | c, b => cb | c, d => cd
  | d, a => da | d, c => dc | d, e => de
  | e, b => eb | e, d => ed
  | _, _ => 0

def owed (m : Mask) : Port → Port → ℕ :=
  match m a, m b, m c, m d, m e with
  | false, false, false, false, false => priceRow 11 11 9 1 9 7 3 5 11 5 3 11
  | true, false, false, false, false => priceRow 1 11 3 11 11 9 5 3 11 3 5 5
  | false, true, false, false, false => priceRow 11 11 11 3 11 3 11 11 3 7 3 11
  | true, true, false, false, false => priceRow 8 4 11 0 11 4 11 4 11 4 4 11
  | false, false, true, false, false => priceRow 11 11 5 5 5 11 3 11 1 11 11 3
  | true, false, true, false, false => priceRow 2 11 4 11 11 11 6 11 0 11 6 6
  | false, true, true, false, false => priceRow 11 11 6 2 6 11 2 11 2 11 2 11
  | true, true, true, false, false => priceRow 11 4 4 11 4 11 4 11 0 11 4 8
  | false, false, false, true, false => priceRow 11 11 11 1 9 5 5 11 11 5 11 1
  | true, false, false, true, false => priceRow 2 11 2 11 11 6 6 11 11 2 11 2
  | false, true, false, true, false => priceRow 11 11 11 2 11 4 11 11 11 6 11 0
  | true, true, false, true, false => priceRow 6 6 11 0 11 6 11 11 11 4 11 2
  | false, false, true, true, false => priceRow 11 11 4 11 4 4 4 11 11 4 11 0
  | true, false, true, true, false => priceRow 2 11 2 11 11 6 6 11 11 2 11 2
  | false, true, true, true, false => priceRow 11 11 11 2 6 4 11 11 11 6 11 0
  | true, true, true, true, false => priceRow 5 5 3 11 3 5 9 11 11 3 11 1
  | false, false, false, false, true => priceRow 11 11 11 3 11 11 1 7 3 7 11 11
  | true, false, false, false, true => priceRow 0 11 6 11 11 11 4 6 2 11 11 11
  | false, true, false, false, true => priceRow 11 11 11 4 11 0 11 8 4 8 11 11
  | true, true, false, false, true => priceRow 11 2 11 2 11 2 11 6 2 6 11 11
  | false, false, true, false, true => priceRow 11 11 8 4 11 11 2 11 4 11 11 11
  | true, false, true, false, true => priceRow 0 11 6 11 11 11 4 11 2 11 11 11
  | false, true, true, false, true => priceRow 11 11 8 4 8 11 0 11 4 11 11 11
  | true, true, true, false, true => priceRow 11 3 7 3 11 11 3 11 3 11 11 11
  | false, false, false, true, true => priceRow 11 11 10 2 10 2 11 6 6 6 11 11
  | true, false, false, true, true => priceRow 0 11 4 11 11 4 4 4 11 4 11 11
  | false, true, false, true, true => priceRow 11 11 11 4 11 2 11 11 4 8 11 11
  | true, true, false, true, true => priceRow 3 11 11 1 11 3 11 5 5 5 11 11
  | false, false, true, true, true => priceRow 11 11 6 6 6 11 2 10 2 10 11 11
  | true, false, true, true, true => priceRow 1 11 5 11 11 5 5 9 1 11 11 11
  | false, true, true, true, true => priceRow 11 11 7 3 7 1 11 11 3 11 11 11
  | true, true, true, true, true => priceRow 11 3 5 11 5 3 7 9 1 9 11 11

/-- Credit required to close a call, beginning at the indicated column
with the given heading. -/
def price (m : Mask) (y : Port) (fwd : Bool) (target : Port) : ℕ :=
  if fwd then
    if oddPort y = oddPort target then 0
    else potential (oddPort y) m + weight y target
  else owed m y target

private def ports (f : Port → Bool) : Bool :=
  f a && f b && f c && f d && f e

private theorem all_ports {f : Port → Bool} (h : ports f = true) (y : Port) :
    f y = true := by
  simp only [ports, Bool.and_eq_true] at h
  cases y <;> tauto

private def both (f : Bool → Bool) : Bool := f false && f true

private theorem all_both {f : Bool → Bool} (h : both f = true) (b : Bool) :
    f b = true := by
  simp only [both, Bool.and_eq_true] at h
  cases b <;> tauto

private def masks (f : Mask → Bool) : Bool :=
  both fun v₀ => both fun v₁ => both fun v₂ => both fun v₃ => both fun v₄ =>
    f (pack v₀ v₁ v₂ v₃ v₄)

private theorem all_masks {f : Mask → Bool} (h : masks f = true) (m : Mask) :
    f m = true := by
  have h' : pack (m a) (m b) (m c) (m d) (m e) = m := by
    funext i
    cases i <;> rfl
  rw [← h']
  exact all_both (all_both (all_both (all_both (all_both h _) _) _) _) _

private def check (m : Mask) (y z : Port) (fwd : Bool) : Bool :=
  if index z = index y + (if dy m y fwd then 1 else -1) then
    let n := toggle m y z
    if dep m y z fwd then
      ports fun u =>
        if oddPort u = oddPort y then
          ports fun t => decide (price m y fwd t ≤ weight z u + owed n u t)
        else true
    else decide (price m y fwd z ≤ potential (oddPort y) n)
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem passed :
    masks (fun m => ports fun y => ports fun z => both (check m y z)) = true := by
  decide +kernel

private theorem valid (m : Mask) (y z : Port) (fwd : Bool) :
    check m y z fwd = true :=
  all_both (all_ports (all_ports (all_masks passed m) y) z) fwd

theorem potential_bound (p : Bool) (m : Mask) : potential p m ≤ 6 := by
  have h : masks (fun m => both fun p => decide (potential p m ≤ 6)) = true := by
    decide +kernel
  exact of_decide_eq_true (all_both (all_masks h m) p)

theorem ret (m : Mask) (y z : Port) (fwd : Bool)
    (h : adjacent m y z fwd) (hd : dep m y z fwd = false) :
    price m y fwd z ≤ potential (oddPort y) (toggle m y z) := by
  unfold adjacent at h
  simpa [check, h, hd] using valid m y z fwd

theorem advance (m : Mask) (y z : Port) (fwd : Bool)
    (h : adjacent m y z fwd) (hd : dep m y z fwd = true)
    (u t : Port) (hu : oddPort u = oddPort y) :
    price m y fwd t ≤ weight z u + owed (toggle m y z) u t := by
  unfold adjacent at h
  have hv := valid m y z fwd
  simp only [check, h, if_true, hd] at hv
  have hu' := all_ports hv u
  simp only [hu, if_true] at hu'
  exact of_decide_eq_true (all_ports hu' t)

end Langton.BoardUpper
