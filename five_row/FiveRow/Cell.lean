import FiveRow.Boards

namespace FiveRow.Cell

/-- The ant's facing before the next turn. Row numbers increase northward. -/
inductive Heading | north | east | south | west deriving DecidableEq, Repr

def Heading.left : Heading → Heading
  | .north => .west | .west => .south | .south => .east | .east => .north

def Heading.right : Heading → Heading
  | .north => .east | .east => .south | .south => .west | .west => .north

structure State where
  masks : List ℕ
  x : ℤ
  y : ℤ
  heading : Heading
  deriving DecidableEq, Repr

def State.inside (s : State) : Bool :=
  decide (0 ≤ s.x ∧ s.x < (s.masks.length : ℤ) ∧ 0 ≤ s.y ∧ s.y < 5)

/-- Result of one turn in a column, with horizontal displacement relative to that column. -/
structure Stroke where
  mask : ℕ
  dx : ℤ
  row : ℤ
  heading : Heading
  deriving DecidableEq, Repr

def turn (mask : ℕ) (y : ℤ) (heading : Heading) : Stroke :=
  let bit := 2 ^ y.toNat
  let h := if mask &&& bit != 0 then heading.left else heading.right
  let m := mask ^^^ bit
  match h with
  | .north => ⟨m, 0, y+1, h⟩
  | .east  => ⟨m, 1, y, h⟩
  | .south => ⟨m, 0, y-1, h⟩
  | .west  => ⟨m, -1, y, h⟩

def place (ms : List ℕ) (x : ℤ) (r : Stroke) : State :=
  ⟨ms.set x.toNat r.mask, x + r.dx, r.row, r.heading⟩

/-- An update from a cell inside the rectangle. Exterior positions are absorbing. -/
def step (s : State) : State :=
  if s.inside then
    place s.masks s.x (turn (s.masks[s.x.toNat]?.getD 0) s.y s.heading)
  else s

def start (n : ℕ) : State := ⟨initialMasks n, halfWidth n, 1, .east⟩

/-- Every update contributing to a path must depart from an interior cell. -/
inductive Path : State → ℕ → State → Prop
  | nil (s : State) : Path s 0 s
  | cons {s f : State} {t : ℕ} : s.inside = true → Path (step s) t f → Path s (t+1) f

theorem Path.join {s m f : State} {a b : ℕ} (p : Path s a m) (q : Path m b f) :
    Path s (a+b) f := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa [Nat.succ_add] using Path.cons h (ih q)

/-- Tail-recursive verifier for a single finite block of an interior path. -/
def run : ℕ → State → Option State
  | 0, s => some s
  | t+1, s => if s.inside then run t (step s) else none

theorem path_of_run {t : ℕ} {s f : State} (h : run t s = some f) : Path s t f := by
  induction t generalizing s with
  | zero => simp [run] at h; subst f; exact .nil s
  | succ t ih =>
    simp only [run] at h
    split at h
    · exact .cons (by assumption) (ih h)
    · contradiction

/-- First exit after exactly t ordinary updates, including the final update. -/
def FirstExitAt (s : State) (t : ℕ) (x y : ℤ) (h : Heading) : Prop :=
  ∃ f, Path s t f ∧ f.inside = false ∧ f.x = x ∧ f.y = y ∧ f.heading = h

/-- A path follows the unique four-heading orbit and every earlier head is inside. -/
theorem Path.orbit {s f : State} {t : ℕ} (p : Path s t f) :
    step^[t] s = f ∧ ∀ k < t, (step^[k] s).inside = true := by
  induction p with
  | nil => exact ⟨rfl, by omega⟩
  | cons h _ ih =>
    refine ⟨ih.1, ?_⟩
    intro k hk
    cases k with
    | zero => exact h
    | succ k => exact ih.2 k (by omega)

/-- The designated time is precisely the least update with exterior head. -/
theorem FirstExitAt.isLeast {s : State} {t : ℕ} {x y : ℤ} {h : Heading}
    (p : FirstExitAt s t x y h) : IsLeast {k : ℕ | (step^[k] s).inside = false} t := by
  obtain ⟨f, path, outside, _⟩ := p
  obtain ⟨atTime, earlier⟩ := path.orbit
  constructor
  · simpa only [Set.mem_setOf_eq, atTime] using outside
  · intro k exited
    by_contra! hk
    have inside := earlier k hk
    change (step^[k] s).inside = false at exited
    simp_all

end FiveRow.Cell
