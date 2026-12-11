import Langton.KernelData
import Langton.SharpLocal

/-!
# The finite checks for the five-row certificate

The stored transition increments are excesses over four. The lower potential
is identically zero and every terminal weight is nonnegative by construction.
These facts remove the need for a separate pass over the automaton states.
The transition to state zero rejects a word. Unused table addresses may
contain arbitrary data, since every required reachable edge is checked.
-/
namespace Langton.BoardUpper.Sharp.Kernel

noncomputable section

def portNum : Port → ℕ
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4

def portAt (n : ℕ) : Port :=
  if n == 0 then .a else if n == 1 then .b else if n == 2 then .c else
    if n == 3 then .d else .e

def digit (p : Bool) (i : Letter) : ℕ :=
  ((portNum i.1 / 2) * (if p then 3 else 2) + portNum i.2 / 2) % 6

def slot (r k : ℕ) := Nat.land (Nat.shiftRight r (Nat.mul 24 k)) 16777215

def raw (p : Bool) (s : ℕ) (i : Letter) : ℕ :=
  slot (entries p s) (Nat.add (digit p i) 1)

def dest (p : Bool) (s : ℕ) (i : Letter) : ℕ :=
  bif Nat.ble s 65535 then
    bif Nat.beq s 0 then 0 else Nat.mod (raw p s i) 65536
  else 0

def gain (p : Bool) (s : ℕ) (i : Letter) : ℕ := Nat.add 4 (Nat.shiftRight (raw p s i) 16)

def terminal (p : Bool) (s : ℕ) := slot (entries p s) 0

def machine : DFA where
  count _ := 65536
  step := dest
  inc p s i := gain p s i
  H p s := terminal p s
  L _ _ := 0

def prev (r : ℕ) : Option Port :=
  if slot r 1 == 0 then none else some (portAt (slot r 1 - 1))

def through (p : Bool) (s : ℕ) : Word → ℕ
  | [] => s
  | i :: w => bif Nat.beq s 0 then 0 else through p (dest p s i) w

def cost (p : Bool) (s : ℕ) : Word → ℕ
  | [] => 0
  | i :: w => Nat.add (gain p s i) (cost p (dest p s i) w)

/-- Product record fields are the mask, previous return, primary, opposite,
and child states, then two biased upper bounds. Zero in the last field
allows the absolute credit to be unbounded. Remaining slots are hints. -/
def edge (p : Bool) (r hint : ℕ) (v : Letter × Word × ℕ) : Bool :=
  let i := v.1
  let u := v.2.1
  let b := machine.bridge p (slot r 3) (prev r) i.1
  bif Nat.beq b 0 then true else
    let c := through (!p) (slot r 4) u
    bif Nat.beq c 0 then true else
      let a := dest p (slot r 2) i
      let g := gain p (slot r 2) i
      let s := rows p hint
      Nat.ble 1 a && Nat.ble (Nat.add hint 1) (count p) &&
      Nat.beq (slot s 0) v.2.2 && decide (prev s = some i.2) &&
      Nat.beq (slot s 2) a && Nat.beq (slot s 3) b && Nat.beq (slot s 4) c &&
      Nat.ble (Nat.add (slot r 5) g) (Nat.add (slot s 5) (cost (!p) (slot r 4) u)) &&
      (Nat.beq (slot s 6) 0 || (Nat.ble 1 (slot r 6) && Nat.ble (Nat.add (slot r 6) g) (slot s 6)))

def allEdges (p : Bool) (r : ℕ) : ℕ → List (Letter × Word × ℕ) → Bool
  | _, [] => true
  | j, v :: vs => edge p r (slot r j) v && allEdges p r (Nat.add j 1) vs

def checkRow (p : Bool) (i : ℕ) : Bool :=
  let r := rows p i
  let a := terminal p (slot r 2)
  (Nat.ble (Nat.add (slot r 5) a) (Nat.add 8388610 (terminal (!p) (slot r 4))) ||
    (Nat.ble 1 (slot r 6) && Nat.ble (Nat.add (slot r 6) a) 8389058)) &&
    allEdges p r 7 (choices p (slot r 0))

def scan (p : Bool) (start n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i ok => Bool.rec (motive := fun _ => Bool) false ok (checkRow p (Nat.add start i))) n

def Covers (p : Bool) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → checkRow p i = true

theorem scan_sound {p : Bool} {lo hi : ℕ} (h : scan p lo (hi-lo) = true) :
    Covers p lo hi := by
  suffices aux : ∀ n, scan p lo n = true → Covers p lo (lo+n) by
    intro i hl hh
    exact aux (hi-lo) h i hl (by omega)
  intro n
  induction n with
  | zero => intro _ i hl hh; omega
  | succ n ih =>
    intro ok i hl hh
    change Bool.rec (motive := fun _ => Bool) false (scan p lo n) (checkRow p (lo+n)) = true at ok
    cases e : checkRow p (lo+n) <;> rw [e] at ok
    · contradiction
    · rcases (show i < lo+n ∨ i = lo+n by omega) with h|rfl
      · exact ih ok i hl h
      · exact e

theorem join {p : Bool} {l m r : ℕ} (h : Covers p l m) (g : Covers p m r) : Covers p l r := by
  intro i hi hi'
  rcases lt_or_ge i m with e|e
  · exact h i hi e
  · exact g i e hi'

end
end Langton.BoardUpper.Sharp.Kernel
