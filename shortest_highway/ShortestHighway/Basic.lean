import Std

namespace Highway

abbrev Pos := Int × Int

def add (p v : Pos) : Pos := (p.1 + v.1, p.2 + v.2)

inductive Dir where
  | north | east | south | west
  deriving Repr, DecidableEq, Inhabited

def Dir.turn (d : Dir) (black : Bool) : Dir :=
  match d, black with
  | .north, false | .south, true => .east
  | .east, false | .west, true => .south
  | .south, false | .north, true => .west
  | .west, false | .east, true => .north

def Dir.move (d : Dir) (p : Pos) : Pos :=
  match d with
  | .north => (p.1, p.2 + 1)
  | .east  => (p.1 + 1, p.2)
  | .south => (p.1, p.2 - 1)
  | .west  => (p.1 - 1, p.2)

structure State where
  pos : Pos
  dir : Dir
  board : Pos → Bool

def step (s : State) : State :=
  let d := s.dir.turn (s.board s.pos)
  ⟨d.move s.pos, d, fun q => if q = s.pos then !(s.board q) else s.board q⟩

def run (s : State) : Nat → State
  | 0 => s
  | n+1 => step (run s n)

def FinitePaint (s : State) : Prop :=
  ∃ l : List Pos, ∀ p, s.board p = true → p ∈ l

structure Translates (s : State) (onset P : Nat) (v : Pos) : Prop where
  positive : 0 < P
  nonzero : v ≠ (0,0)
  pos_shift : ∀ t, (run s (onset+t+P)).pos = add (run s (onset+t)).pos v
  dir_shift : ∀ t, (run s (onset+t+P)).dir = (run s (onset+t)).dir

theorem run_add (s : State) (t n : Nat) : run s (t+n) = run (run s t) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

end Highway
